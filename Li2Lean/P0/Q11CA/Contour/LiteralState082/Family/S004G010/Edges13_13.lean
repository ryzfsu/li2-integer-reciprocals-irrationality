/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082F04U : Rat := ((574399556092522003229 : Rat) / 86133886866642605000)
def q11EdgeS004G010082F04LogArgument : Rat := ((333216053446892619039785716229507086426441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082F04AtanArgument : Rat := ((574399556092522003229 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082F04U_exact : q11EdgeS004G010082X + frequencyEdge 4 = q11EdgeS004G010082F04U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 2 + (9 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (574399556092522003229 : Int) * 86133886866642605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G010082X + frequencyEdge 4) = N3.frac (574399556092522003229) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082F04U = N3.frac (574399556092522003229) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (574399556092522003229 : Int) * 86133886866642605000 = (574399556092522003229 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X + frequencyEdge 4) = q11EdgeS004G010082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082F04LogArgument_exact : q11EdgeS004G010082F04U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082F04LogArgument := by
  have hBridge1 : q11EdgeS004G010082F04U = N3.frac (574399556092522003229) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574399556092522003229 : Int) * (574399556092522003229 : Int) * (7419046466755587434695464801186025000000 : Int) = (329934850039286331158496653729507086426441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082F04U * q11EdgeS004G010082F04U) = N3.frac (329934850039286331158496653729507086426441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04U ^ 2) = (q11EdgeS004G010082F04U * q11EdgeS004G010082F04U) := pow_two q11EdgeS004G010082F04U
  have hBridge8 : (q11EdgeS004G010082F04U ^ 2) = N3.frac (329934850039286331158496653729507086426441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((329934850039286331158496653729507086426441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (333216053446892619039785716229507086426441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082F04U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (333216053446892619039785716229507086426441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082F04LogArgument = N3.frac (333216053446892619039785716229507086426441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333216053446892619039785716229507086426441 : Int) * 7419046466755587434695464801186025000000 = (333216053446892619039785716229507086426441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082F04U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082F04AtanArgument_exact : q11EdgeS004G010082F04U / q11EdgeS004G010082Y = q11EdgeS004G010082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G010082F04U = N3.frac (574399556092522003229) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (574399556092522003229 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (574399556092522003229 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082F04U / q11EdgeS004G010082Y) = N3.frac (574399556092522003229) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082F04AtanArgument = N3.frac (574399556092522003229) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (574399556092522003229 : Int) * 57281789493750000000 = (574399556092522003229 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082F04U / q11EdgeS004G010082Y) = q11EdgeS004G010082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082F04LogK : Int := 6
def q11EdgeS004G010082F04LogDown : Rat := ((771609698615 : Rat) / 1099511627776)
def q11EdgeS004G010082F04LogUp : Rat := ((96451212327 : Rat) / 137438953472)
def q11EdgeS004G010082F04LogY : Rat := ((-327901929161 : Rat) / 1871121326391)
theorem q11EdgeS004G010082F04LogK_exact : logRed q11EdgeS004G010082F04LogArgument = q11EdgeS004G010082F04LogK := by
  have hBridge1 : q11EdgeS004G010082F04LogArgument = N3.frac (333216053446892619039785716229507086426441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-223461792906224478735938538665945776839 : Int) * 333216053446892619039785716229507086426441 + (10036472619767996102398176300129763175287 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082F04LogArgument.num = (333216053446892619039785716229507086426441 : Int) ∧ q11EdgeS004G010082F04LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-223461792906224478735938538665945776839) (10036472619767996102398176300129763175287) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 333216053446892619039785716229507086426441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (333216053446892619039785716229507086426441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 333216053446892619039785716229507086426441 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (237409486936178797910254873637952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333216053446892619039785716229507086426441 : Int) * 1 * (237409486936178797910254873637952800000000 : Int) = (333216053446892619039785716229507086426441 : Int) * 7419046466755587434695464801186025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082F04LogArgument / pow2z (5 : Int)) = N3.frac (333216053446892619039785716229507086426441) (237409486936178797910254873637952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (237409486936178797910254873637952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237409486936178797910254873637952799999999 rfl
  have hInt41 : (4 : Int) * 237409486936178797910254873637952800000000 < (333216053446892619039785716229507086426441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50010212595962665478337654136710059279322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G010082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G010082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 333216053446892619039785716229507086426441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G010082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G010082F04LogDown_exact : rdn (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK) = q11EdgeS004G010082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogArgument = N3.frac (333216053446892619039785716229507086426441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (474818973872357595820509747275905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (333216053446892619039785716229507086426441 : Int) * 1 * (474818973872357595820509747275905600000000 : Int) = (333216053446892619039785716229507086426441 : Int) * 7419046466755587434695464801186025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK) = N3.frac (333216053446892619039785716229507086426441) (474818973872357595820509747275905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (474818973872357595820509747275905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (771609698615 : Int) * 474818973872357595820509747275905600000000 ≤ (333216053446892619039785716229507086426441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154115138945133226508020531672514796425216 rfl
  have hInt18 : (333216053446892619039785716229507086426441 : Int) * 1099511627776 < ((771609698615 : Int)+1) * 474818973872357595820509747275905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320703834927224369312489215603390803574783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK)) = N3.frac (771609698615) 1099511627776 := root129_rdn_cert (771609698615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F04LogDown = N3.frac (771609698615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771609698615 : Int) * 1099511627776 = (771609698615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK)) = q11EdgeS004G010082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F04LogUp_exact : rup (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK) = q11EdgeS004G010082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogArgument = N3.frac (333216053446892619039785716229507086426441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (474818973872357595820509747275905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (333216053446892619039785716229507086426441 : Int) * 1 * (474818973872357595820509747275905600000000 : Int) = (333216053446892619039785716229507086426441 : Int) * 7419046466755587434695464801186025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK) = N3.frac (333216053446892619039785716229507086426441) (474818973872357595820509747275905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (474818973872357595820509747275905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((771609698616 : Int)-1) * 474818973872357595820509747275905600000000 < (333216053446892619039785716229507086426441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154115138945133226508020531672514796425215 rfl
  have hInt18 : (333216053446892619039785716229507086426441 : Int) * 1099511627776 ≤ (771609698616 : Int) * 474818973872357595820509747275905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320703834927224369312489215603390803574784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK)) = N3.frac (771609698616) 1099511627776 := root129_rup_cert (771609698616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F04LogUp = N3.frac (96451212327) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771609698616 : Int) * 137438953472 = (96451212327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082F04LogArgument / pow2z q11EdgeS004G010082F04LogK)) = q11EdgeS004G010082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F04LogY_exact : logCoordinate q11EdgeS004G010082F04LogDown = q11EdgeS004G010082F04LogY := by
  have hBridge1 : q11EdgeS004G010082F04LogDown = N3.frac (771609698615) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((771609698615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-327901929161 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082F04LogDown - (1 : Rat)) = N3.frac (-327901929161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((771609698615 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1871121326391 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082F04LogDown + (1 : Rat)) = N3.frac (1871121326391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-327901929161 : Int) * 1099511627776 * (1871121326391 : Int) = (-327901929161 : Int) * 1099511627776 * (1871121326391 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082F04LogDown - (1 : Rat)) / (q11EdgeS004G010082F04LogDown + (1 : Rat))) = N3.frac (-327901929161) (1871121326391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082F04LogDown = ((q11EdgeS004G010082F04LogDown - (1 : Rat)) / (q11EdgeS004G010082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082F04LogDown = N3.frac (-327901929161) (1871121326391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt23 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-327901929161 : Int) * 1871121326391 = (-327901929161 : Int) * 1871121326391 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082F04LogDown = q11EdgeS004G010082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082F04LogH0 : Rat := ((204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772 : Rat) / 202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385)
def q11EdgeS004G010082F04LogH1 : Rat := ((19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147 : Rat) / 57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585)
def q11EdgeS004G010082F04LogH2 : Rat := ((3378736220146866701865933502057960926643676982604389673895161003961182178912 : Rat) / 16522372984715789450021493316491123893116786354913449463236167279810597388785)
def q11EdgeS004G010082F04LogH3 : Rat := ((138135877181231862608315482774314757973997967945111 : Rat) / 943840307070514016200947580416845952453430890380397)
def q11EdgeS004G010082F04LogH4 : Rat := ((4386635808350546204823220 : Rat) / 38512045198827366683933691)
def q11EdgeS004G010082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F04LogP1 : Rat := ((107519675147505462163921 : Rat) / 3501095018075215153084881)
def q11EdgeS004G010082F04LogP2 : Rat := ((11560480543825103726937026659541929699874094241 : Rat) / 12257666325591091119492825719699298083810790784161)
def q11EdgeS004G010082F04LogP3 : Rat := ((1242979112621132435015496555564406720548603549521913946183305744078961 : Rat) / 42915254505755297272783099523353568553550094428346621982431603324183369841)
def q11EdgeS004G010082F04LogP4 : Rat := ((133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081 : Rat) / 150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921)
def q11EdgeS004G010082F04LogP5 : Rat := ((14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601 : Rat) / 526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401)
def q11EdgeS004G010082F04LogP6 : Rat := ((1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521 : Rat) / 1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281)
theorem q11EdgeS004G010082F04LogH6_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 6 0 = q11EdgeS004G010082F04LogH6 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082F04LogH5_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 5 1 = q11EdgeS004G010082F04LogH5 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107519675147505462163921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3501095018075215153084881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH6)) = q11EdgeS004G010082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 5 0 q11EdgeS004G010082F04LogH6 q11EdgeS004G010082F04LogH5 q11EdgeS004G010082F04LogH6_exact hBridge32
theorem q11EdgeS004G010082F04LogH4_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 4 2 = q11EdgeS004G010082F04LogH4 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH4 = N3.frac (4386635808350546204823220) (38512045198827366683933691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38512045198827366683933691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107519675147505462163921 : Int) * (1 : Int) * (38512045198827366683933691 : Int) = (107519675147505462163921 : Int) * 3501095018075215153084881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH5) = N3.frac (107519675147505462163921) (38512045198827366683933691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38512045198827366683933691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38512045198827366683933691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38512045198827366683933691 + (107519675147505462163921 : Int) * 9) * (38512045198827366683933691 : Int) = (4386635808350546204823220 : Int) * 9 * 38512045198827366683933691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH5)) = N3.frac (4386635808350546204823220) (38512045198827366683933691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38512045198827366683933691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38512045198827366683933691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4386635808350546204823220 : Int) * 38512045198827366683933691 = (4386635808350546204823220 : Int) * 38512045198827366683933691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH5)) = q11EdgeS004G010082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 4 1 q11EdgeS004G010082F04LogH5 q11EdgeS004G010082F04LogH4 q11EdgeS004G010082F04LogH5_exact hBridge32
theorem q11EdgeS004G010082F04LogH3_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 3 3 = q11EdgeS004G010082F04LogH3 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH3 = N3.frac (138135877181231862608315482774314757973997967945111) (943840307070514016200947580416845952453430890380397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F04LogH4 = N3.frac (4386635808350546204823220) (38512045198827366683933691) := rfl
  have hInt19 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38512045198827366683933691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134834329581502002314421082916692278921918698625771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107519675147505462163921 : Int) * (4386635808350546204823220 : Int) * (134834329581502002314421082916692278921918698625771 : Int) = (471649657104265756270628551088925578868467045620 : Int) * 3501095018075215153084881 * 38512045198827366683933691 := rfl
  have hBridge23 : ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH4) = N3.frac (471649657104265756270628551088925578868467045620) (134834329581502002314421082916692278921918698625771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134834329581502002314421082916692278921918698625771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (943840307070514016200947580416845952453430890380397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134834329581502002314421082916692278921918698625771 + (471649657104265756270628551088925578868467045620 : Int) * 7) * (943840307070514016200947580416845952453430890380397 : Int) = (138135877181231862608315482774314757973997967945111 : Int) * 7 * 134834329581502002314421082916692278921918698625771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH4)) = N3.frac (138135877181231862608315482774314757973997967945111) (943840307070514016200947580416845952453430890380397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (943840307070514016200947580416845952453430890380397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (943840307070514016200947580416845952453430890380397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138135877181231862608315482774314757973997967945111 : Int) * 943840307070514016200947580416845952453430890380397 = (138135877181231862608315482774314757973997967945111 : Int) * 943840307070514016200947580416845952453430890380397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH4)) = q11EdgeS004G010082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 3 2 q11EdgeS004G010082F04LogH4 q11EdgeS004G010082F04LogH3 q11EdgeS004G010082F04LogH4_exact hBridge32
theorem q11EdgeS004G010082F04LogH2_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 2 4 = q11EdgeS004G010082F04LogH2 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH2 = N3.frac (3378736220146866701865933502057960926643676982604389673895161003961182178912) (16522372984715789450021493316491123893116786354913449463236167279810597388785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F04LogH3 = N3.frac (138135877181231862608315482774314757973997967945111) (943840307070514016200947580416845952453430890380397) := rfl
  have hInt19 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (943840307070514016200947580416845952453430890380397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3304474596943157890004298663298224778623357270982689892647233455962119477757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107519675147505462163921 : Int) * (138135877181231862608315482774314757973997967945111 : Int) * (3304474596943157890004298663298224778623357270982689892647233455962119477757 : Int) = (14852324640741762372326967751947229604063942324339956249585509599812540231 : Int) * 3501095018075215153084881 * 943840307070514016200947580416845952453430890380397 := rfl
  have hBridge23 : ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH3) = N3.frac (14852324640741762372326967751947229604063942324339956249585509599812540231) (3304474596943157890004298663298224778623357270982689892647233455962119477757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3304474596943157890004298663298224778623357270982689892647233455962119477757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16522372984715789450021493316491123893116786354913449463236167279810597388785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3304474596943157890004298663298224778623357270982689892647233455962119477757 + (14852324640741762372326967751947229604063942324339956249585509599812540231 : Int) * 5) * (16522372984715789450021493316491123893116786354913449463236167279810597388785 : Int) = (3378736220146866701865933502057960926643676982604389673895161003961182178912 : Int) * 5 * 3304474596943157890004298663298224778623357270982689892647233455962119477757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH3)) = N3.frac (3378736220146866701865933502057960926643676982604389673895161003961182178912) (16522372984715789450021493316491123893116786354913449463236167279810597388785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16522372984715789450021493316491123893116786354913449463236167279810597388785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16522372984715789450021493316491123893116786354913449463236167279810597388785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3378736220146866701865933502057960926643676982604389673895161003961182178912 : Int) * 16522372984715789450021493316491123893116786354913449463236167279810597388785 = (3378736220146866701865933502057960926643676982604389673895161003961182178912 : Int) * 16522372984715789450021493316491123893116786354913449463236167279810597388785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH3)) = q11EdgeS004G010082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 2 3 q11EdgeS004G010082F04LogH3 q11EdgeS004G010082F04LogH2 q11EdgeS004G010082F04LogH3_exact hBridge32
theorem q11EdgeS004G010082F04LogH1_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 1 5 = q11EdgeS004G010082F04LogH1 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH1 = N3.frac (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147) (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F04LogH2 = N3.frac (3378736220146866701865933502057960926643676982604389673895161003961182178912) (16522372984715789450021493316491123893116786354913449463236167279810597388785) := rfl
  have hInt19 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16522372984715789450021493316491123893116786354913449463236167279810597388785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107519675147505462163921 : Int) * (3378736220146866701865933502057960926643676982604389673895161003961182178912 : Int) * (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) = (363280620799301607735690164366729109914330152827971327064748331960009243680656787896902161293433952 : Int) * 3501095018075215153084881 * 16522372984715789450021493316491123893116786354913449463236167279810597388785 := rfl
  have hBridge23 : ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH2) = N3.frac (363280620799301607735690164366729109914330152827971327064748331960009243680656787896902161293433952) (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 + (363280620799301607735690164366729109914330152827971327064748331960009243680656787896902161293433952 : Int) * 3) * (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) = (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147 : Int) * 3 * 57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH2)) = N3.frac (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147) (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147 : Int) * 57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 = (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147 : Int) * 57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH2)) = q11EdgeS004G010082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 1 4 q11EdgeS004G010082F04LogH2 q11EdgeS004G010082F04LogH1 q11EdgeS004G010082F04LogH2_exact hBridge32
theorem q11EdgeS004G010082F04LogH0_exact : hsum (q11EdgeS004G010082F04LogY ^ 2) 0 6 = q11EdgeS004G010082F04LogH0 := by
  have hBridge1 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt2 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge6 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge8 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F04LogH0 = N3.frac (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772) (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F04LogH1 = N3.frac (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147) (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585) := rfl
  have hInt19 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107519675147505462163921 : Int) * (19645413201988959408661727014234123943516855779600529845949979254122002311164813315105724686647587147 : Int) * (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) = (2112268445616368022968077627466300440496374672798508146366914682279479070493337503664206395984694271753820294663456046723387 : Int) * 3501095018075215153084881 * 57846397743568973402778110549602184500807576880317675556655692766485979202452469581626467576062459585 := rfl
  have hBridge23 : ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH1) = N3.frac (2112268445616368022968077627466300440496374672798508146366914682279479070493337503664206395984694271753820294663456046723387) (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 + (2112268445616368022968077627466300440496374672798508146366914682279479070493337503664206395984694271753820294663456046723387 : Int) * 1) * (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) = (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772 : Int) * 1 * 202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH1)) = N3.frac (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772) (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772 : Int) * 202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 = (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772 : Int) * 202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F04LogY ^ 2) * q11EdgeS004G010082F04LogH1)) = q11EdgeS004G010082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 0 5 q11EdgeS004G010082F04LogH1 q11EdgeS004G010082F04LogH0 q11EdgeS004G010082F04LogH1_exact hBridge32
theorem q11EdgeS004G010082F04LogP0_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F04LogP0 := by
  have hBridge1 : q11EdgeS004G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082F04LogP1_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F04LogP1 := by
  have hBridge1 : q11EdgeS004G010082F04LogP1 = N3.frac (107519675147505462163921) (3501095018075215153084881) := rfl
  have hBridge2 : q11EdgeS004G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt4 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge8 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge10 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107519675147505462163921 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1 * 3501095018075215153084881 := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogP0 * (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107519675147505462163921 : Int) * 3501095018075215153084881 = (107519675147505462163921 : Int) * 3501095018075215153084881 := rfl
  have hBridge19 : (q11EdgeS004G010082F04LogP0 * (q11EdgeS004G010082F04LogY ^ 2)) = q11EdgeS004G010082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 0 q11EdgeS004G010082F04LogP0 q11EdgeS004G010082F04LogP1 q11EdgeS004G010082F04LogP0_exact hBridge19
theorem q11EdgeS004G010082F04LogP2_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F04LogP2 := by
  have hBridge1 : q11EdgeS004G010082F04LogP2 = N3.frac (11560480543825103726937026659541929699874094241) (12257666325591091119492825719699298083810790784161) := rfl
  have hBridge2 : q11EdgeS004G010082F04LogP1 = N3.frac (107519675147505462163921) (3501095018075215153084881) := rfl
  have hBridge3 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt4 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge8 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge10 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge9.trans hBridge8
  have hInt11 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12257666325591091119492825719699298083810790784161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107519675147505462163921 : Int) * (107519675147505462163921 : Int) * (12257666325591091119492825719699298083810790784161 : Int) = (11560480543825103726937026659541929699874094241 : Int) * 3501095018075215153084881 * 3501095018075215153084881 := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogP1 * (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (11560480543825103726937026659541929699874094241) (12257666325591091119492825719699298083810790784161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12257666325591091119492825719699298083810790784161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12257666325591091119492825719699298083810790784161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11560480543825103726937026659541929699874094241 : Int) * 12257666325591091119492825719699298083810790784161 = (11560480543825103726937026659541929699874094241 : Int) * 12257666325591091119492825719699298083810790784161 := rfl
  have hBridge19 : (q11EdgeS004G010082F04LogP1 * (q11EdgeS004G010082F04LogY ^ 2)) = q11EdgeS004G010082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 1 q11EdgeS004G010082F04LogP1 q11EdgeS004G010082F04LogP2 q11EdgeS004G010082F04LogP1_exact hBridge19
theorem q11EdgeS004G010082F04LogP3_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F04LogP3 := by
  have hBridge1 : q11EdgeS004G010082F04LogP3 = N3.frac (1242979112621132435015496555564406720548603549521913946183305744078961) (42915254505755297272783099523353568553550094428346621982431603324183369841) := rfl
  have hBridge2 : q11EdgeS004G010082F04LogP2 = N3.frac (11560480543825103726937026659541929699874094241) (12257666325591091119492825719699298083810790784161) := rfl
  have hBridge3 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt4 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge8 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge10 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge9.trans hBridge8
  have hInt11 : (12257666325591091119492825719699298083810790784161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42915254505755297272783099523353568553550094428346621982431603324183369841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11560480543825103726937026659541929699874094241 : Int) * (107519675147505462163921 : Int) * (42915254505755297272783099523353568553550094428346621982431603324183369841 : Int) = (1242979112621132435015496555564406720548603549521913946183305744078961 : Int) * 12257666325591091119492825719699298083810790784161 * 3501095018075215153084881 := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogP2 * (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (1242979112621132435015496555564406720548603549521913946183305744078961) (42915254505755297272783099523353568553550094428346621982431603324183369841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42915254505755297272783099523353568553550094428346621982431603324183369841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42915254505755297272783099523353568553550094428346621982431603324183369841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1242979112621132435015496555564406720548603549521913946183305744078961 : Int) * 42915254505755297272783099523353568553550094428346621982431603324183369841 = (1242979112621132435015496555564406720548603549521913946183305744078961 : Int) * 42915254505755297272783099523353568553550094428346621982431603324183369841 := rfl
  have hBridge19 : (q11EdgeS004G010082F04LogP2 * (q11EdgeS004G010082F04LogY ^ 2)) = q11EdgeS004G010082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 2 q11EdgeS004G010082F04LogP2 q11EdgeS004G010082F04LogP3 q11EdgeS004G010082F04LogP2_exact hBridge19
theorem q11EdgeS004G010082F04LogP4_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F04LogP4 := by
  have hBridge1 : q11EdgeS004G010082F04LogP4 = N3.frac (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081) (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921) := rfl
  have hBridge2 : q11EdgeS004G010082F04LogP3 = N3.frac (1242979112621132435015496555564406720548603549521913946183305744078961) (42915254505755297272783099523353568553550094428346621982431603324183369841) := rfl
  have hBridge3 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt4 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge8 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge10 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge9.trans hBridge8
  have hInt11 : (42915254505755297272783099523353568553550094428346621982431603324183369841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1242979112621132435015496555564406720548603549521913946183305744078961 : Int) * (107519675147505462163921 : Int) * (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 : Int) = (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081 : Int) * 42915254505755297272783099523353568553550094428346621982431603324183369841 * 3501095018075215153084881 := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogP3 * (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081) (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081 : Int) * 150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 = (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081 : Int) * 150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 := rfl
  have hBridge19 : (q11EdgeS004G010082F04LogP3 * (q11EdgeS004G010082F04LogY ^ 2)) = q11EdgeS004G010082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 3 q11EdgeS004G010082F04LogP3 q11EdgeS004G010082F04LogP4 q11EdgeS004G010082F04LogP3_exact hBridge19
theorem q11EdgeS004G010082F04LogP5_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F04LogP5 := by
  have hBridge1 : q11EdgeS004G010082F04LogP5 = N3.frac (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601) (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401) := rfl
  have hBridge2 : q11EdgeS004G010082F04LogP4 = N3.frac (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081) (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921) := rfl
  have hBridge3 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt4 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge8 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge10 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge9.trans hBridge8
  have hInt11 : (150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133644710404158766012105359528018898629313370303542366937713962226196367497609567660149366081 : Int) * (107519675147505462163921 : Int) * (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 : Int) = (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601 : Int) * 150250383749529801046176910518447232469630069819006949497806994198664881045331089822406409288473921 * 3501095018075215153084881 := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogP4 * (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601) (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601 : Int) * 526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 = (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601 : Int) * 526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 := rfl
  have hBridge19 : (q11EdgeS004G010082F04LogP4 * (q11EdgeS004G010082F04LogY ^ 2)) = q11EdgeS004G010082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 4 q11EdgeS004G010082F04LogP4 q11EdgeS004G010082F04LogP5 q11EdgeS004G010082F04LogP4_exact hBridge19
theorem q11EdgeS004G010082F04LogP6_exact : (q11EdgeS004G010082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F04LogP6 := by
  have hBridge1 : q11EdgeS004G010082F04LogP6 = N3.frac (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521) (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281) := rfl
  have hBridge2 : q11EdgeS004G010082F04LogP5 = N3.frac (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601) (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401) := rfl
  have hBridge3 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hInt4 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge8 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge10 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge9.trans hBridge8
  have hInt11 : (526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14369435847837593943951434398336353107808571274431947953490524506770901472346198084246788222391392848204378659363601 : Int) * (107519675147505462163921 : Int) * (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 : Int) = (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521 : Int) * 526040870009368051900084169849558998127622534000663505688241629285348472392817357635865835955802758774054443531339867888401 * 3501095018075215153084881 := rfl
  have hBridge15 : (q11EdgeS004G010082F04LogP5 * (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521) (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521 : Int) * 1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 = (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521 : Int) * 1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 := rfl
  have hBridge19 : (q11EdgeS004G010082F04LogP5 * (q11EdgeS004G010082F04LogY ^ 2)) = q11EdgeS004G010082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04LogY ^ 2) 5 q11EdgeS004G010082F04LogP5 q11EdgeS004G010082F04LogP6 q11EdgeS004G010082F04LogP5_exact hBridge19
def q11EdgeS004G010082F04LogPositive : QI := ⟨((4183356473269 : Rat) / 1099511627776), ((4183356473939 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F04LogPositive_exact : logPos q11EdgeS004G010082F04LogArgument q11EdgeS004G010082F04LogK = q11EdgeS004G010082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082F04LogArgument q11EdgeS004G010082F04LogK q11EdgeS004G010082F04LogDown q11EdgeS004G010082F04LogUp q11EdgeS004G010082F04LogY q11EdgeS004G010082F04LogH0 q11EdgeS004G010082F04LogP6 q11EdgeS004G010082F04LogPositive
    q11EdgeS004G010082F04LogDown_exact q11EdgeS004G010082F04LogUp_exact q11EdgeS004G010082F04LogY_exact q11EdgeS004G010082F04LogH0_exact q11EdgeS004G010082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04LogDown = N3.frac (771609698615) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F04LogUp = N3.frac (96451212327) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G010082F04LogY = N3.frac (-327901929161) (1871121326391) := rfl
  have hBridge7 : q11EdgeS004G010082F04LogH0 = N3.frac (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772) (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385) := rfl
  have hBridge8 : q11EdgeS004G010082F04LogP6 = N3.frac (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521) (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (771609698615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771609698614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1871121326391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871121326390 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-327901929161 : Int) * 1 < (0 : Int) * 1871121326391 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327901929160 rfl
  have hBridge16 : q11EdgeS004G010082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082F04LogY) = N3.frac (327901929161) (1871121326391) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-327901929161) (1871121326391))
  have hInt18 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-327901929161 : Int) * (204638003399223068004500483019546514719631050263053957836339941957138640941728020193472553238968756399764781054229305183757772 : Int) * (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) = (-67101196094260519647248803012265624647940904419411949297972220479144526340330315606408814666762134265687936634306572527814791042127189292 : Int) * 1871121326391 * 202525734953606699981532405392080214279134675590255449689973027274859161871234682689808346842984062128010960759565849137034385 := rfl
  have hBridge22 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0) = N3.frac (-67101196094260519647248803012265624647940904419411949297972220479144526340330315606408814666762134265687936634306572527814791042127189292) (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67101196094260519647248803012265624647940904419411949297972220479144526340330315606408814666762134265687936634306572527814791042127189292 : Int) * (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) = (-134202392188521039294497606024531249295881808838823898595944440958289052680660631212817629333524268531375873268613145055629582084254378584 : Int) * 1 * 378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) = N3.frac (-134202392188521039294497606024531249295881808838823898595944440958289052680660631212817629333524268531375873268613145055629582084254378584) (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3446079827776520184025048076498064774345111604921854140127825448259386823428750890956787600143449100140867079817858612283492832319429561364022805980193133430871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327901929161 : Int) * (1544997074412417829405724731577289900212576420213391304756318392863276296241368923013136402074148836764078046132212337992553545710202839521 : Int) * (3446079827776520184025048076498064774345111604921854140127825448259386823428750890956787600143449100140867079817858612283492832319429561364022805980193133430871 : Int) = (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * 1871121326391 * 1841719069293750344402408725385198759003134193421954868200695765461504220562393793547565833722078404206876333669113429696899024765827527466588365281 := rfl
  have hBridge32 : ((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) = N3.frac (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881) (3446079827776520184025048076498064774345111604921854140127825448259386823428750890956787600143449100140867079817858612283492832319429561364022805980193133430871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1871121326391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-327901929161 : Int) * (-327901929161 : Int) * (3501095018075215153084881 : Int) = (107519675147505462163921 : Int) * 1871121326391 * 1871121326391 := rfl
  have hBridge37 : (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) = N3.frac (107519675147505462163921) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082F04LogY ^ 2) = (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogY) := pow_two q11EdgeS004G010082F04LogY
  have hBridge39 : (q11EdgeS004G010082F04LogY ^ 2) = N3.frac (107519675147505462163921) (3501095018075215153084881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3501095018075215153084881 - (107519675147505462163921 : Int) * 1) * (3501095018075215153084881 : Int) = (3393575342927709690920960 : Int) * 1 * 3501095018075215153084881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2)) = N3.frac (3393575342927709690920960) (3501095018075215153084881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3446079827776520184025048076498064774345111604921854140127825448259386823428750890956787600143449100140867079817858612283492832319429561364022805980193133430871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3501095018075215153084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3340249685577579443902362779390800585980534049789003799422597585254651840290990109892071147989361339044345562637058989698154725661031141570369303179813044879360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3393575342927709690920960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * 3501095018075215153084881 * (3340249685577579443902362779390800585980534049789003799422597585254651840290990109892071147989361339044345562637058989698154725661031141570369303179813044879360 : Int) = (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * 3446079827776520184025048076498064774345111604921854140127825448259386823428750890956787600143449100140867079817858612283492832319429561364022805980193133430871 * (3393575342927709690920960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))) = N3.frac (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881) (3340249685577579443902362779390800585980534049789003799422597585254651840290990109892071147989361339044345562637058989698154725661031141570369303179813044879360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3340249685577579443902362779390800585980534049789003799422597585254651840290990109892071147989361339044345562637058989698154725661031141570369303179813044879360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * (1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 : Int) = (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * 1 * 3340249685577579443902362779390800585980534049789003799422597585254651840290990109892071147989361339044345562637058989698154725661031141570369303179813044879360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2)))) = N3.frac (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881) (1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G010082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G010082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((96451212327 : Int) * 1099511627776 - (771609698615 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082F04LogUp - q11EdgeS004G010082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (771609698615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (771609698615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (771609698615 : Int) = (1 : Int) * 1099511627776 * (771609698615 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082F04LogUp - q11EdgeS004G010082F04LogDown) / q11EdgeS004G010082F04LogDown) = N3.frac (1) (771609698615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2624481895810955277351856469521343317556133896262788699546326674128655017371492229200913044848783909249128656357689206191407284447953039805290166784138820976640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-134202392188521039294497606024531249295881808838823898595944440958289052680660631212817629333524268531375873268613145055629582084254378584 : Int) * 1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 - (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * 378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535) * (2624481895810955277351856469521343317556133896262788699546326674128655017371492229200913044848783909249128656357689206191407284447953039805290166784138820976640 : Int) = (-929440672414218501095907708670457164852555175695416344983204850625333143782704903202121834306618522850360979283945200023062172435044879471194153897302665720549 : Int) * 378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 * 1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) = N3.frac (-929440672414218501095907708670457164852555175695416344983204850625333143782704903202121834306618522850360979283945200023062172435044879471194153897302665720549) (2624481895810955277351856469521343317556133896262788699546326674128655017371492229200913044848783909249128656357689206191407284447953039805290166784138820976640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2624481895810955277351856469521343317556133896262788699546326674128655017371492229200913044848783909249128656357689206191407284447953039805290166784138820976640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (250290097790809180960832259132513362651456250788000936464913051045289518105649207038966469273451224255478730808037682170048454708857826214341179541028864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-929440672414218501095907708670457164852555175695416344983204850625333143782704903202121834306618522850360979283945200023062172435044879471194153897302665720549 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2624481895810955277351856469521343317556133896262788699546326674128655017371492229200913044848783909249128656357689206191407284447953039805290166784138820976640) * (250290097790809180960832259132513362651456250788000936464913051045289518105649207038966469273451224255478730808037682170048454708857826214341179541028864000000000000000000000 : Int) = (952288883844154762628032305002326888717243949765500918200503427546077496866710832460576601634575658916728889334605029033288889405451406718335570971296673626978021527202370603 : Int) * 2624481895810955277351856469521343317556133896262788699546326674128655017371492229200913044848783909249128656357689206191407284447953039805290166784138820976640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogK : Rat) * L2.lo)) = N3.frac (952288883844154762628032305002326888717243949765500918200503427546077496866710832460576601634575658916728889334605029033288889405451406718335570971296673626978021527202370603) (250290097790809180960832259132513362651456250788000936464913051045289518105649207038966469273451224255478730808037682170048454708857826214341179541028864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-134202392188521039294497606024531249295881808838823898595944440958289052680660631212817629333524268531375873268613145055629582084254378584 : Int) * 1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 + (506607521247932876796529333661522252655864992182110404115779676023815392048507803151520315185347965341985271952319980092644481690966306919555993171881 : Int) * 378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535) * (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 : Int) = (-2168694898584721346738943557056518271138132223812961528958668354610059711318331899115893723604294241958290539154646805736798548335711853032366775016962270087487 : Int) * 378950221814704679318789309581977850948641972106160267858418500527548095088223213023396201562427315741437018931025104478593981181374954535 * 1670124842788789721951181389695400292990267024894501899711298792627325920145495054946035573994680669522172781318529494849077362830515570785184651589906522439680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) = N3.frac (-2168694898584721346738943557056518271138132223812961528958668354610059711318331899115893723604294241958290539154646805736798548335711853032366775016962270087487) (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771609698615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2168694898584721346738943557056518271138132223812961528958668354610059711318331899115893723604294241958290539154646805736798548335711853032366775016962270087487 : Int) * 771609698615 + (1 : Int) * 6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160) * (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 : Int) = (-2168694898576784962448780467406793964155273792174673535805771610549295027527473279672835050551361229387782351489645782403117856143453199013385253345446539741503 : Int) * 6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 * 771609698615 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogUp - q11EdgeS004G010082F04LogDown) / q11EdgeS004G010082F04LogDown)) = N3.frac (-2168694898576784962448780467406793964155273792174673535805771610549295027527473279672835050551361229387782351489645782403117856143453199013385253345446539741503) (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (584010228178554755575275271309197846186731251838668851751463785772342208913181483090921761638052856596117038552087925063446394320668261166796085595734016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2168694898576784962448780467406793964155273792174673535805771610549295027527473279672835050551361229387782351489645782403117856143453199013385253345446539741503 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160) * (584010228178554755575275271309197846186731251838668851751463785772342208913181483090921761638052856596117038552087925063446394320668261166796085595734016000000000000000000000 : Int) = (2222007395991419611830929214337834445940683309425210399087691386202220505526639069041648265320848626267572147967240784384194697602167781305129470820982606495123023988993216753 : Int) * 6123791090225562313820998428883134407630979091279840298941428906300195040533481868135463771313829121581300198167941481113283663711890426212343722496323915612160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogUp - q11EdgeS004G010082F04LogDown) / q11EdgeS004G010082F04LogDown)) + ((q11EdgeS004G010082F04LogK : Rat) * L2.hi)) = N3.frac (2222007395991419611830929214337834445940683309425210399087691386202220505526639069041648265320848626267572147967240784384194697602167781305129470820982606495123023988993216753) (584010228178554755575275271309197846186731251838668851751463785772342208913181483090921761638052856596117038552087925063446394320668261166796085595734016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (250290097790809180960832259132513362651456250788000936464913051045289518105649207038966469273451224255478730808037682170048454708857826214341179541028864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4183356473269 : Int) * 250290097790809180960832259132513362651456250788000936464913051045289518105649207038966469273451224255478730808037682170048454708857826214341179541028864000000000000000000000 ≤ (952288883844154762628032305002326888717243949765500918200503427546077496866710832460576601634575658916728889334605029033288889405451406718335570971296673626978021527202370603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164167973957030893344726767538459643616688306130146982302013366259578601623419452240818785070416385223404277076180247352365001790151868976734402239377861150247965070540668928 rfl
  have hInt115 : (952288883844154762628032305002326888717243949765500918200503427546077496866710832460576601634575658916728889334605029033288889405451406718335570971296673626978021527202370603 : Int) * 1099511627776 < ((4183356473269 : Int)+1) * 250290097790809180960832259132513362651456250788000936464913051045289518105649207038966469273451224255478730808037682170048454708857826214341179541028864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86122123833778287616105491594053719034767944657853954162899684785710916482229754798147684203034839032074453731857434817683452918705957237606777301651002849752034929459331071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogK : Rat) * L2.lo))) = N3.frac (4183356473269) 1099511627776 := root129_rdn_cert (4183356473269 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (584010228178554755575275271309197846186731251838668851751463785772342208913181483090921761638052856596117038552087925063446394320668261166796085595734016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4183356473939 : Int)-1) * 584010228178554755575275271309197846186731251838668851751463785772342208913181483090921761638052856596117038552087925063446394320668261166796085595734016000000000000000000000 < (2222007395991419611830929214337834445940683309425210399087691386202220505526639069041648265320848626267572147967240784384194697602167781305129470820982606495123023988993216753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71164181030042441452950868095652273985361929555343030451219654747482659708102316576890803151184355356293220435070648076855378507519878377395454551911303513428459513423331327 rfl
  have hInt119 : (2222007395991419611830929214337834445940683309425210399087691386202220505526639069041648265320848626267572147967240784384194697602167781305129470820982606495123023988993216753 : Int) * 1099511627776 ≤ (4183356473939 : Int) * 584010228178554755575275271309197846186731251838668851751463785772342208913181483090921761638052856596117038552087925063446394320668261166796085595734016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512846047148512314122324403213545572201369322283325821300244131024859549205079166514030958486868501239823818117017276986591015813148382789400631043822712486571540486576668672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogUp - q11EdgeS004G010082F04LogDown) / q11EdgeS004G010082F04LogDown)) + ((q11EdgeS004G010082F04LogK : Rat) * L2.hi))) = N3.frac (4183356473939) 1099511627776 := root129_rup_cert (4183356473939 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082F04LogPositive.lo = N3.frac (4183356473269) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G010082F04LogPositive.hi = N3.frac (4183356473939) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4183356473269 : Int) * 1099511627776 = (4183356473269 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogK : Rat) * L2.lo))) = q11EdgeS004G010082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4183356473939 : Int) * 1099511627776 = (4183356473939 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082F04LogY * q11EdgeS004G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F04LogY) * q11EdgeS004G010082F04LogP6) / ((1 : Rat) - (q11EdgeS004G010082F04LogY ^ 2))))) + ((q11EdgeS004G010082F04LogUp - q11EdgeS004G010082F04LogDown) / q11EdgeS004G010082F04LogDown)) + ((q11EdgeS004G010082F04LogK : Rat) * L2.hi))) = q11EdgeS004G010082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082F04LogValue : QI := ⟨((4183356473269 : Rat) / 1099511627776), ((4183356473939 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F04LogValue_exact : logI q11EdgeS004G010082F04LogArgument = q11EdgeS004G010082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082F04LogArgument q11EdgeS004G010082F04LogK q11EdgeS004G010082F04LogPositive q11EdgeS004G010082F04LogValue q11EdgeS004G010082F04LogK_exact q11EdgeS004G010082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04LogArgument = N3.frac (333216053446892619039785716229507086426441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (333216053446892619039785716229507086426441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333216053446892619039785716229507086426440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F04LogPositive.lo = N3.frac (4183356473269) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G010082F04LogPositive.hi = N3.frac (4183356473939) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082F04LogValue.lo = N3.frac (4183356473269) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G010082F04LogValue.hi = N3.frac (4183356473939) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4183356473269 : Int) * 1099511627776 = (4183356473269 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G010082F04LogPositive.lo = q11EdgeS004G010082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4183356473939 : Int) * 1099511627776 = (4183356473939 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082F04LogPositive.hi = q11EdgeS004G010082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082F04AtanMagnitude : Rat := ((574399556092522003229 : Rat) / 57281789493750000000)
def q11EdgeS004G010082F04AtanReduced : Rat := ((57281789493750000000 : Rat) / 574399556092522003229)
def q11EdgeS004G010082F04AtanRatio : Rat := ((57281789493750000000 : Rat) / 574399556092522003229)
def q11EdgeS004G010082F04AtanDown : Rat := ((109648402301 : Rat) / 1099511627776)
def q11EdgeS004G010082F04AtanUp : Rat := ((54824201151 : Rat) / 549755813888)
def q11EdgeS004G010082F04AtanIndex : Nat := 0
theorem q11EdgeS004G010082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082F04AtanArgument = q11EdgeS004G010082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082F04AtanArgument = N3.frac (574399556092522003229) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (574399556092522003229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574399556092522003229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082F04AtanMagnitude = N3.frac (574399556092522003229) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (574399556092522003229 : Int) * 57281789493750000000 = (574399556092522003229 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082F04AtanArgument = q11EdgeS004G010082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082F04AtanMagnitude = q11EdgeS004G010082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G010082F04AtanMagnitude = N3.frac (574399556092522003229) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (574399556092522003229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517117766598772003228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (574399556092522003229 : Int) = (57281789493750000000 : Int) * 1 * (574399556092522003229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082F04AtanMagnitude) = N3.frac (57281789493750000000) (574399556092522003229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082F04AtanReduced = N3.frac (57281789493750000000) (574399556092522003229) := rfl
  have hInt14 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 574399556092522003229 = (57281789493750000000 : Int) * 574399556092522003229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082F04AtanMagnitude) = q11EdgeS004G010082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082F04AtanIndex_exact : atIdx q11EdgeS004G010082F04AtanReduced = q11EdgeS004G010082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G010082F04AtanReduced = N3.frac (57281789493750000000) (574399556092522003229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (574399556092522003229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574399556092522003228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57281789493750000000 : Int) * 8 < (1 : Int) * 574399556092522003229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116145240142522003228 rfl
  have hBridge13 : q11EdgeS004G010082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G010082F04AtanIndex]
theorem q11EdgeS004G010082F04AtanRatio_exact : (q11EdgeS004G010082F04AtanReduced - (q11EdgeS004G010082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082F04AtanReduced * ((q11EdgeS004G010082F04AtanIndex : Rat) / 4)) = q11EdgeS004G010082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G010082F04AtanReduced = N3.frac (57281789493750000000) (574399556092522003229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G010082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G010082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G010082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 1 - (0 : Int) * 574399556092522003229) * (574399556092522003229 : Int) = (57281789493750000000 : Int) * 574399556092522003229 * 1 := rfl
  have hBridge16 : (q11EdgeS004G010082F04AtanReduced - ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (57281789493750000000) (574399556092522003229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 574399556092522003229 * 1 := rfl
  have hBridge22 : (q11EdgeS004G010082F04AtanReduced * ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082F04AtanReduced * ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57281789493750000000 : Int) * 1 * (574399556092522003229 : Int) = (57281789493750000000 : Int) * 574399556092522003229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F04AtanReduced - ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F04AtanReduced * ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57281789493750000000) (574399556092522003229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082F04AtanRatio = N3.frac (57281789493750000000) (574399556092522003229) := rfl
  have hInt35 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (574399556092522003229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57281789493750000000 : Int) * 574399556092522003229 = (57281789493750000000 : Int) * 574399556092522003229 := rfl
  have hBridge38 : ((q11EdgeS004G010082F04AtanReduced - ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F04AtanReduced * ((q11EdgeS004G010082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082F04AtanDown_exact : rdn q11EdgeS004G010082F04AtanRatio = q11EdgeS004G010082F04AtanDown := by
  have hBridge1 : q11EdgeS004G010082F04AtanRatio = N3.frac (57281789493750000000) (574399556092522003229) := rfl
  have hInt2 : 0 < (574399556092522003229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109648402301 : Int) * 574399556092522003229 ≤ (57281789493750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246569290652186970071 rfl
  have hInt4 : (57281789493750000000 : Int) * 1099511627776 < ((109648402301 : Int)+1) * 574399556092522003229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327830265440335033157 rfl
  have hBridge5 : (rdn q11EdgeS004G010082F04AtanRatio) = N3.frac (109648402301) 1099511627776 := root129_rdn_cert (109648402301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109648402301 : Int) * 1099511627776 = (109648402301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082F04AtanRatio) = q11EdgeS004G010082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082F04AtanUp_exact : rup q11EdgeS004G010082F04AtanRatio = q11EdgeS004G010082F04AtanUp := by
  have hBridge1 : q11EdgeS004G010082F04AtanRatio = N3.frac (57281789493750000000) (574399556092522003229) := rfl
  have hInt2 : 0 < (574399556092522003229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109648402302 : Int)-1) * 574399556092522003229 < (57281789493750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246569290652186970070 rfl
  have hInt4 : (57281789493750000000 : Int) * 1099511627776 ≤ (109648402302 : Int) * 574399556092522003229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327830265440335033158 rfl
  have hBridge5 : (rup q11EdgeS004G010082F04AtanRatio) = N3.frac (109648402302) 1099511627776 := root129_rup_cert (109648402302 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F04AtanUp = N3.frac (54824201151) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109648402302 : Int) * 549755813888 = (54824201151 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082F04AtanRatio) = q11EdgeS004G010082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082F04AtanH0 : Rat := ((8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G010082F04AtanH1 : Rat := ((2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G010082F04AtanH2 : Rat := ((1215793951862166878842780418029058491191620849244566008597096502599179652093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082F04AtanH3 : Rat := ((143578601306999627562134581013062320518285859159535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082F04AtanH4 : Rat := ((13189979066616463442916527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F04AtanP1 : Rat := ((12022772127161942094601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082F04AtanP2 : Rat := ((144547049621662089931340025214657759233349201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082F04AtanP3 : Rat := ((1737856239254813122223208842336780935512997494818126244542409763801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082F04AtanP4 : Rat := ((20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082F04AtanP5 : Rat := ((251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082F04AtanP6 : Rat := ((3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082F04AtanH6_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 6 0 = q11EdgeS004G010082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082F04AtanH5_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 5 1 = q11EdgeS004G010082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12022772127161942094601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH6)) = q11EdgeS004G010082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F04AtanDown ^ 2) 5 0 q11EdgeS004G010082F04AtanH6 q11EdgeS004G010082F04AtanH5 q11EdgeS004G010082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e1f2f98ee65fadc4 : q11EdgeS004G010082F04AtanH4 = N3.frac (13189979066616463442916527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanH4_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 4 2 = q11EdgeS004G010082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH4 = N3.frac (13189979066616463442916527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1f2f98ee65fadc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12022772127161942094601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12022772127161942094601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH5) = N3.frac (-12022772127161942094601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12022772127161942094601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189979066616463442916527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH5)) = N3.frac (13189979066616463442916527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189979066616463442916527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189979066616463442916527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH5)) = q11EdgeS004G010082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F04AtanDown ^ 2) 4 1 q11EdgeS004G010082F04AtanH5 q11EdgeS004G010082F04AtanH4 q11EdgeS004G010082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9c22e732a070a49 : q11EdgeS004G010082F04AtanH3 = N3.frac (143578601306999627562134581013062320518285859159535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanH3_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 3 3 = q11EdgeS004G010082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH3 = N3.frac (143578601306999627562134581013062320518285859159535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9c22e732a070a49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F04AtanH4 = N3.frac (13189979066616463442916527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1f2f98ee65fadc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12022772127161942094601 : Int) * (13189979066616463442916527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-158580112679965905718602489407099775378780370727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH4) = N3.frac (-158580112679965905718602489407099775378780370727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-158580112679965905718602489407099775378780370727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143578601306999627562134581013062320518285859159535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH4)) = N3.frac (143578601306999627562134581013062320518285859159535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143578601306999627562134581013062320518285859159535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143578601306999627562134581013062320518285859159535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH4)) = q11EdgeS004G010082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F04AtanDown ^ 2) 3 2 q11EdgeS004G010082F04AtanH4 q11EdgeS004G010082F04AtanH3 q11EdgeS004G010082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35884be206fb6e62 : q11EdgeS004G010082F04AtanH2 = N3.frac (1215793951862166878842780418029058491191620849244566008597096502599179652093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanH2_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 2 4 = q11EdgeS004G010082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH2 = N3.frac (1215793951862166878842780418029058491191620849244566008597096502599179652093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35884be206fb6e62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F04AtanH3 = N3.frac (143578601306999627562134581013062320518285859159535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9c22e732a070a49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12022772127161942094601 : Int) * (143578601306999627562134581013062320518285859159535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1726212805850692311688949997156808055365098258047585876235318979321170535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH3) = N3.frac (-1726212805850692311688949997156808055365098258047585876235318979321170535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1726212805850692311688949997156808055365098258047585876235318979321170535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215793951862166878842780418029058491191620849244566008597096502599179652093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH3)) = N3.frac (1215793951862166878842780418029058491191620849244566008597096502599179652093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215793951862166878842780418029058491191620849244566008597096502599179652093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215793951862166878842780418029058491191620849244566008597096502599179652093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH3)) = q11EdgeS004G010082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F04AtanDown ^ 2) 2 3 q11EdgeS004G010082F04AtanH3 q11EdgeS004G010082F04AtanH2 q11EdgeS004G010082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b838c99c6194b36 : q11EdgeS004G010082F04AtanH1 = N3.frac (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanH1_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 1 5 = q11EdgeS004G010082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH1 = N3.frac (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b838c99c6194b36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F04AtanH2 = N3.frac (1215793951862166878842780418029058491191620849244566008597096502599179652093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35884be206fb6e62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12022772127161942094601 : Int) * (1215793951862166878842780418029058491191620849244566008597096502599179652093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14617213636820527915941353093867579155813626278397153003159701672528020155367120205415238873649893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH2) = N3.frac (-14617213636820527915941353093867579155813626278397153003159701672528020155367120205415238873649893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14617213636820527915941353093867579155813626278397153003159701672528020155367120205415238873649893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH2)) = N3.frac (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH2)) = q11EdgeS004G010082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F04AtanDown ^ 2) 1 4 q11EdgeS004G010082F04AtanH2 q11EdgeS004G010082F04AtanH1 q11EdgeS004G010082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cf924ea0a7b1281 : q11EdgeS004G010082F04AtanH0 = N3.frac (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanH0_exact : hsum (-q11EdgeS004G010082F04AtanDown ^ 2) 0 6 = q11EdgeS004G010082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge8 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (-12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F04AtanH0 = N3.frac (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cf924ea0a7b1281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F04AtanH1 = N3.frac (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b838c99c6194b36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12022772127161942094601 : Int) * (2452447812851830617250308717531965113210310097043536796285673355362135763121272715071105971538095387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29485221207674256061715083728703204111472332205366635012426240672554170823979352199887296170731033699175396405636915705587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH1) = N3.frac (-29485221207674256061715083728703204111472332205366635012426240672554170823979352199887296170731033699175396405636915705587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29485221207674256061715083728703204111472332205366635012426240672554170823979352199887296170731033699175396405636915705587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH1)) = N3.frac (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F04AtanDown ^ 2)) * q11EdgeS004G010082F04AtanH1)) = q11EdgeS004G010082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F04AtanDown ^ 2) 0 5 q11EdgeS004G010082F04AtanH1 q11EdgeS004G010082F04AtanH0 q11EdgeS004G010082F04AtanH1_exact hBridge33
theorem q11EdgeS004G010082F04AtanP0_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1fae3dc73808013b : q11EdgeS004G010082F04AtanP1 = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanP1_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP1 = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fae3dc73808013b
  have hBridge2 : q11EdgeS004G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge10 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12022772127161942094601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04AtanP0 * (q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12022772127161942094601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12022772127161942094601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F04AtanP0 * (q11EdgeS004G010082F04AtanDown ^ 2)) = q11EdgeS004G010082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04AtanDown ^ 2) 0 q11EdgeS004G010082F04AtanP0 q11EdgeS004G010082F04AtanP1 q11EdgeS004G010082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c67dfb99b7ef6204 : q11EdgeS004G010082F04AtanP2 = N3.frac (144547049621662089931340025214657759233349201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanP2_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP2 = N3.frac (144547049621662089931340025214657759233349201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c67dfb99b7ef6204
  have hBridge2 : q11EdgeS004G010082F04AtanP1 = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fae3dc73808013b
  have hBridge3 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge10 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12022772127161942094601 : Int) * (12022772127161942094601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (144547049621662089931340025214657759233349201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04AtanP1 * (q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (144547049621662089931340025214657759233349201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144547049621662089931340025214657759233349201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (144547049621662089931340025214657759233349201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F04AtanP1 * (q11EdgeS004G010082F04AtanDown ^ 2)) = q11EdgeS004G010082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04AtanDown ^ 2) 1 q11EdgeS004G010082F04AtanP1 q11EdgeS004G010082F04AtanP2 q11EdgeS004G010082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7336aeb7a8f0533 : q11EdgeS004G010082F04AtanP3 = N3.frac (1737856239254813122223208842336780935512997494818126244542409763801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanP3_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP3 = N3.frac (1737856239254813122223208842336780935512997494818126244542409763801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7336aeb7a8f0533
  have hBridge2 : q11EdgeS004G010082F04AtanP2 = N3.frac (144547049621662089931340025214657759233349201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c67dfb99b7ef6204
  have hBridge3 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge10 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144547049621662089931340025214657759233349201 : Int) * (12022772127161942094601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1737856239254813122223208842336780935512997494818126244542409763801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04AtanP2 * (q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (1737856239254813122223208842336780935512997494818126244542409763801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1737856239254813122223208842336780935512997494818126244542409763801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1737856239254813122223208842336780935512997494818126244542409763801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F04AtanP2 * (q11EdgeS004G010082F04AtanDown ^ 2)) = q11EdgeS004G010082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04AtanDown ^ 2) 2 q11EdgeS004G010082F04AtanP2 q11EdgeS004G010082F04AtanP3 q11EdgeS004G010082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edaa42dd7bdd3892 : q11EdgeS004G010082F04AtanP4 = N3.frac (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanP4_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP4 = N3.frac (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edaa42dd7bdd3892
  have hBridge2 : q11EdgeS004G010082F04AtanP3 = N3.frac (1737856239254813122223208842336780935512997494818126244542409763801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7336aeb7a8f0533
  have hBridge3 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge10 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1737856239254813122223208842336780935512997494818126244542409763801 : Int) * (12022772127161942094601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04AtanP3 * (q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F04AtanP3 * (q11EdgeS004G010082F04AtanDown ^ 2)) = q11EdgeS004G010082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04AtanDown ^ 2) 3 q11EdgeS004G010082F04AtanP3 q11EdgeS004G010082F04AtanP4 q11EdgeS004G010082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d4e65779af2d967 : q11EdgeS004G010082F04AtanP5 = N3.frac (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanP5_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP5 = N3.frac (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d4e65779af2d967
  have hBridge2 : q11EdgeS004G010082F04AtanP4 = N3.frac (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edaa42dd7bdd3892
  have hBridge3 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge10 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20893849554327242535959380578530234440174133399080854268022582985222564156652967607338401 : Int) * (12022772127161942094601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04AtanP4 * (q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F04AtanP4 * (q11EdgeS004G010082F04AtanDown ^ 2)) = q11EdgeS004G010082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04AtanDown ^ 2) 4 q11EdgeS004G010082F04AtanP4 q11EdgeS004G010082F04AtanP5 q11EdgeS004G010082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad30e489fdd98e4d : q11EdgeS004G010082F04AtanP6 = N3.frac (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanP6_exact : (q11EdgeS004G010082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G010082F04AtanP6 = N3.frac (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad30e489fdd98e4d
  have hBridge2 : q11EdgeS004G010082F04AtanP5 = N3.frac (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d4e65779af2d967
  have hBridge3 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109648402301 : Int) * (109648402301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12022772127161942094601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F04AtanDown ^ 2) = (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanDown) := pow_two q11EdgeS004G010082F04AtanDown
  have hBridge10 : (q11EdgeS004G010082F04AtanDown ^ 2) = N3.frac (12022772127161942094601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251201992050880537559207160023408242408042725392098449898758043509598304977073846031038494863343910956562073001 : Int) * (12022772127161942094601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F04AtanP5 * (q11EdgeS004G010082F04AtanDown ^ 2)) = N3.frac (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F04AtanP5 * (q11EdgeS004G010082F04AtanDown ^ 2)) = q11EdgeS004G010082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F04AtanDown ^ 2) 5 q11EdgeS004G010082F04AtanP5 q11EdgeS004G010082F04AtanP6 q11EdgeS004G010082F04AtanP5_exact hBridge19
def q11EdgeS004G010082F04AtanSeries : QI := ⟨((15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Rat) / (45045 * 2 ^ 520)), ((15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G010082F04AtanShifted : QI := ⟨((15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Rat) / (45045 * 2 ^ 520)), ((15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G010082F04AtanPositive : QI := ⟨((4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G010082F04AtanValue : QI := ⟨((404455438713 : Rat) / 274877906944), ((808910877427 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_85a6f91188925174 : q11EdgeS004G010082F04AtanSeries.lo = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70502c81b4843ff2 : q11EdgeS004G010082F04AtanSeries.hi = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanSeries_exact : atser q11EdgeS004G010082F04AtanRatio = q11EdgeS004G010082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082F04AtanRatio q11EdgeS004G010082F04AtanDown q11EdgeS004G010082F04AtanUp q11EdgeS004G010082F04AtanH0 q11EdgeS004G010082F04AtanP6 q11EdgeS004G010082F04AtanSeries
    q11EdgeS004G010082F04AtanDown_exact q11EdgeS004G010082F04AtanUp_exact q11EdgeS004G010082F04AtanH0_exact q11EdgeS004G010082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04AtanDown = N3.frac (109648402301) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F04AtanUp = N3.frac (54824201151) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082F04AtanH0 = N3.frac (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cf924ea0a7b1281
  have hBridge7 : q11EdgeS004G010082F04AtanP6 = N3.frac (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad30e489fdd98e4d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109648402301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109648402301 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109648402301 : Int) * (8918010606363464007096044847261732940440958239947892836945808429740789839464375387191833852944946552226229094479933148842253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (977845614691126052078000644158492591695893861431747443062670198839895217467083038812492840969658373163444474915726648275841069331224153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanH0) = N3.frac (977845614691126052078000644158492591695893861431747443062670198839895217467083038812492840969658373163444474915726648275841069331224153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109648402301 : Int) * (3020144308316882269534275801767024143912542762435722784561391249415661891999249852838765734817165190981156691217086938754656609967601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) = N3.frac (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) / (13 : Rat)) = N3.frac (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((977845614691126052078000644158492591695893861431747443062670198839895217467083038812492840969658373163444474915726648275841069331224153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanH0) - ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) / (13 : Rat))) = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((977845614691126052078000644158492591695893861431747443062670198839895217467083038812492840969658373163444474915726648275841069331224153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (331153998125404887279948189020839990007302608975418002535299379548189526304128561054280032179526411541075365788889181985863135906836361023849901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15367856545562673138551323355161397865109914645264840756013891636707563155502490263020836893597480339013314166611621658565417449981237982686475074053667843003029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanH0) + ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) / (13 : Rat))) = N3.frac (15367856545562673138551323355161397865109914645264840756013891636707563155502490263020836893597480339013314166611621658565417449981237982686475074053667843003029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54824201151 : Int) * 1099511627776 - (109648402301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G010082F04AtanUp - q11EdgeS004G010082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15367856545562673138551323355161397865109914645264840756013891636707563155502490263020836893597480339013314166611621658565417449981237982686475074053667843003029 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanH0) + ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F04AtanUp - q11EdgeS004G010082F04AtanDown)) = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082F04AtanSeries.lo = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85a6f91188925174
  have hBridge52 : q11EdgeS004G010082F04AtanSeries.hi = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70502c81b4843ff2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanH0) - ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) / (13 : Rat))) = q11EdgeS004G010082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanH0) + ((q11EdgeS004G010082F04AtanDown * q11EdgeS004G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F04AtanUp - q11EdgeS004G010082F04AtanDown)) = q11EdgeS004G010082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7829f39069433e1c : q11EdgeS004G010082F04AtanShifted.lo = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae8017617cfa1989 : q11EdgeS004G010082F04AtanShifted.hi = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanShifted_exact : atanS q11EdgeS004G010082F04AtanReduced = q11EdgeS004G010082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082F04AtanReduced q11EdgeS004G010082F04AtanRatio q11EdgeS004G010082F04AtanIndex q11EdgeS004G010082F04AtanSeries q11EdgeS004G010082F04AtanShifted
    q11EdgeS004G010082F04AtanIndex_exact q11EdgeS004G010082F04AtanRatio_exact q11EdgeS004G010082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04AtanSeries.lo = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85a6f91188925174
  have hBridge5 : q11EdgeS004G010082F04AtanSeries.hi = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70502c81b4843ff2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G010082F04AtanSeries.lo) = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G010082F04AtanSeries.hi) = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G010082F04AtanShifted.lo = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7829f39069433e1c
  have hBridge17 : q11EdgeS004G010082F04AtanShifted.hi = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae8017617cfa1989
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G010082F04AtanSeries.lo) = q11EdgeS004G010082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G010082F04AtanSeries.hi) = q11EdgeS004G010082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G010082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_218b810c78e1e7c3 : q11EdgeS004G010082F04AtanPositive.lo = N3.frac (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a8f7724691bbb05 : q11EdgeS004G010082F04AtanPositive.hi = N3.frac (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F04AtanPositive_exact : atanP q11EdgeS004G010082F04AtanMagnitude = q11EdgeS004G010082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082F04AtanMagnitude q11EdgeS004G010082F04AtanReduced q11EdgeS004G010082F04AtanShifted q11EdgeS004G010082F04AtanPositive
    q11EdgeS004G010082F04AtanReduced_exact q11EdgeS004G010082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04AtanMagnitude = N3.frac (574399556092522003229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (574399556092522003229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517117766598772003228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082F04AtanShifted.lo = N3.frac (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7829f39069433e1c
  have hBridge24 : q11EdgeS004G010082F04AtanShifted.hi = N3.frac (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae8017617cfa1989
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15367856545703292302000307225223981912325947821507286359350235262198013880748815132995973235955799527425809162452516062677781211309563436750948614865289683980949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F04AtanShifted.hi) = N3.frac (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15367856545560378241344314299292547824160000224134090148933691989949993530802221309603549282669374178390310048579642006280500447950075951154640698071772563189099 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F04AtanShifted.lo) = N3.frac (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082F04AtanPositive.lo = N3.frac (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_218b810c78e1e7c3
  have hBridge46 : q11EdgeS004G010082F04AtanPositive.hi = N3.frac (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a8f7724691bbb05
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F04AtanShifted.hi) = q11EdgeS004G010082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F04AtanShifted.lo) = q11EdgeS004G010082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082F04AtanValue_exact : atanI q11EdgeS004G010082F04AtanArgument = q11EdgeS004G010082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082F04AtanArgument q11EdgeS004G010082F04AtanMagnitude q11EdgeS004G010082F04AtanPositive q11EdgeS004G010082F04AtanValue
    q11EdgeS004G010082F04AtanMagnitude_exact q11EdgeS004G010082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04AtanArgument = N3.frac (574399556092522003229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (574399556092522003229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574399556092522003229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F04AtanPositive.lo = N3.frac (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_218b810c78e1e7c3
  have hBridge10 : q11EdgeS004G010082F04AtanPositive.hi = N3.frac (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a8f7724691bbb05
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1617821754852 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1328473346743530135353929710471588426593372660926474587204423527676700330864318088231110360482992330774596993206310830303917839062541660853865133704728950720112748749737951232 rfl
  have hInt13 : (4339155993975041351059590307123220417240265304594183957372420447302487338445948830945229390453296113344175858164267196666054227580823459243489147819465479902668751371966311807 : Int) * 1099511627776 < ((1617821754852 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1620524251910104075340952887400395649638600158353722481641073665841106606316653218263227665693414724402636820524208037668285987359646489747878536800539887679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G010082F04AtanPositive.lo) = N3.frac (1617821754852) 1099511627776 := root129_rdn_cert (1617821754852 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1617821754854 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1376600845630550440704498206349594273922535858943863618686516842512767474298051472269880959593230668608600003517948430299428904239030221003280890587469309625878453218101428223 rfl
  have hInt17 : (4339155993977767220456354203158088512155547494938226727836293310213433389668979452277206394218913367433629571798889047775933941482840301584378378865515269547733934873418437249 : Int) * 1099511627776 ≤ (1617821754854 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1572396753023083769990384391522389802309436960336333450158980351005039462882919834224457066583176386568633810212570437672774922183157929598462779917799528774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G010082F04AtanPositive.hi) = N3.frac (1617821754854) 1099511627776 := root129_rup_cert (1617821754854 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082F04AtanValue.lo = N3.frac (404455438713) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G010082F04AtanValue.hi = N3.frac (808910877427) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617821754852 : Int) * 274877906944 = (404455438713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082F04AtanPositive.lo) = q11EdgeS004G010082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617821754854 : Int) * 549755813888 = (808910877427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082F04AtanPositive.hi) = q11EdgeS004G010082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082F04 : EV := ⟨⟨((480771715553 : Rat) / 68719476736), ((1923086862771 : Rat) / 274877906944)⟩, ⟨((4183356473269 : Rat) / 2199023255552), ((4183356473939 : Rat) / 2199023255552)⟩, ⟨((404455438713 : Rat) / 274877906944), ((808910877427 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G010082F04AtU_exact : edge q11EdgeS004G010082F04U q11EdgeS004G010082Y = q11EdgeS004G010082F04 := by
  refine q11Edge082_exact q11EdgeS004G010082F04U q11EdgeS004G010082Y q11EdgeS004G010082F04LogArgument q11EdgeS004G010082F04AtanArgument q11EdgeS004G010082F04LogValue q11EdgeS004G010082F04AtanValue q11EdgeS004G010082F04
    q11EdgeS004G010082F04LogArgument_exact q11EdgeS004G010082F04AtanArgument_exact q11EdgeS004G010082F04LogValue_exact q11EdgeS004G010082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F04U = N3.frac (574399556092522003229) (86133886866642605000) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (86133886866642605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86133886866642604999 rfl
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (574399556092522003229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574399556092522003229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082F04LogValue.lo = N3.frac (4183356473269) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G010082F04LogValue.hi = N3.frac (4183356473939) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4183356473269 : Int) * (2199023255552 : Int) = (4183356473269 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) = N3.frac (4183356473269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4183356473939 : Int) * (2199023255552 : Int) = (4183356473939 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) = N3.frac (4183356473939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082F04AtanValue.lo = N3.frac (404455438713) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G010082F04AtanValue.hi = N3.frac (808910877427) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4183356473269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1984333217717 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) - (1 : Rat)) = N3.frac (1984333217717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (574399556092522003229 : Int) * (1984333217717 : Int) * (189410420310832077719165992960000 : Int) = (1139800119396290618029024234008193 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) - (1 : Rat))) = N3.frac (1139800119396290618029024234008193) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (404455438713 : Int) * (295953781735675121436196864 : Int) = (289599141249504630269296875 : Int) * 17226777373328521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.lo) = N3.frac (289599141249504630269296875) (295953781735675121436196864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11141789430048945748186234880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1139800119396290618029024234008193 : Int) * 295953781735675121436196864 + (289599141249504630269296875 : Int) * 189410420310832077719165992960000) * (11141789430048945748186234880000 : Int) = (77949621752704328317727896118129 : Int) * 189410420310832077719165992960000 * 295953781735675121436196864 := rfl
  have hBridge57 : ((q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.lo)) = N3.frac (77949621752704328317727896118129) (11141789430048945748186234880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4183356473939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1984333218387 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) - (1 : Rat)) = N3.frac (1984333218387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (574399556092522003229 : Int) * (1984333218387 : Int) * (189410420310832077719165992960000 : Int) = (1139800119781138320611013976171623 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) - (1 : Rat))) = N3.frac (1139800119781138320611013976171623) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (808910877427 : Int) * (591907563471350242872393728 : Int) = (579198282499725282907265625 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.hi) = N3.frac (579198282499725282907265625) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1139800119781138320611013976171623 : Int) * 591907563471350242872393728 + (579198282499725282907265625 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (1325143570181050411141338976171623 : Int) * 189410420310832077719165992960000 * 591907563471350242872393728 := rfl
  have hBridge77 : ((q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.hi)) = N3.frac (1325143570181050411141338976171623) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11141789430048945748186234880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7692347448848 : Int) * 11141789430048945748186234880000 ≤ (77949621752704328317727896118129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 814380833390276329334955311104 rfl
  have hInt80 : (77949621752704328317727896118129 : Int) * 1099511627776 < ((7692347448848 : Int)+1) * 11141789430048945748186234880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10327408596658669418851279568895 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.lo))) = N3.frac (7692347448848) 1099511627776 := root129_rdn_cert (7692347448848 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7692347451084 : Int)-1) * 189410420310832077719165992960000 < (1325143570181050411141338976171623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78006965668181452223759094120447 rfl
  have hInt84 : (1325143570181050411141338976171623 : Int) * 1099511627776 ≤ (7692347451084 : Int) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111403454642650625495406898839552 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.hi))) = N3.frac (7692347451084) 1099511627776 := root129_rup_cert (7692347451084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082F04.g.lo = N3.frac (480771715553) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7692347448848 : Int) * 68719476736 = (480771715553 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.lo))) = q11EdgeS004G010082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082F04.g.hi = N3.frac (1923086862771) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7692347451084 : Int) * 274877906944 = (1923086862771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F04AtanValue.hi))) = q11EdgeS004G010082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082F04.l.lo = N3.frac (4183356473269) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4183356473269 : Int) * 2199023255552 = (4183356473269 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.lo) = q11EdgeS004G010082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082F04.l.hi = N3.frac (4183356473939) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4183356473939 : Int) * 2199023255552 = (4183356473939 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F04LogValue.hi) = q11EdgeS004G010082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082F04.a.lo = N3.frac (404455438713) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404455438713 : Int) * 274877906944 = (404455438713 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G010082F04AtanValue.lo = q11EdgeS004G010082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082F04.a.hi = N3.frac (808910877427) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (808910877427 : Int) * 549755813888 = (808910877427 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G010082F04AtanValue.hi = q11EdgeS004G010082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082F04_exact : edge (q11EdgeS004G010082X + frequencyEdge 4) q11EdgeS004G010082Y = q11EdgeS004G010082F04 := by
  rw [q11EdgeS004G010082F04U_exact]
  exact q11EdgeS004G010082F04AtU_exact

end Li2Lean.P0.Q11Data
end
