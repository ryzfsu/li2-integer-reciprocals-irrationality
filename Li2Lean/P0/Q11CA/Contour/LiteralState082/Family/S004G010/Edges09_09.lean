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
def q11EdgeS004G010082F00U : Rat := ((229864008625951583229 : Rat) / 86133886866642605000)
def q11EdgeS004G010082F00LogArgument : Rat := ((56118665869197831743031490710891714066441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082F00AtanArgument : Rat := ((76621336208650527743 : Rat) / 19093929831250000000)
theorem q11EdgeS004G010082F00U_exact : q11EdgeS004G010082X + frequencyEdge 0 = q11EdgeS004G010082F00U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 2 + (1 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (229864008625951583229 : Int) * 86133886866642605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G010082X + frequencyEdge 0) = N3.frac (229864008625951583229) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082F00U = N3.frac (229864008625951583229) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (229864008625951583229 : Int) * 86133886866642605000 = (229864008625951583229 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X + frequencyEdge 0) = q11EdgeS004G010082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082F00LogArgument_exact : q11EdgeS004G010082F00U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082F00LogArgument := by
  have hBridge1 : q11EdgeS004G010082F00U = N3.frac (229864008625951583229) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229864008625951583229 : Int) * (229864008625951583229 : Int) * (7419046466755587434695464801186025000000 : Int) = (52837462461591543861742428210891714066441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082F00U * q11EdgeS004G010082F00U) = N3.frac (52837462461591543861742428210891714066441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00U ^ 2) = (q11EdgeS004G010082F00U * q11EdgeS004G010082F00U) := pow_two q11EdgeS004G010082F00U
  have hBridge8 : (q11EdgeS004G010082F00U ^ 2) = N3.frac (52837462461591543861742428210891714066441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52837462461591543861742428210891714066441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (56118665869197831743031490710891714066441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082F00U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (56118665869197831743031490710891714066441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082F00LogArgument = N3.frac (56118665869197831743031490710891714066441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56118665869197831743031490710891714066441 : Int) * 7419046466755587434695464801186025000000 = (56118665869197831743031490710891714066441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082F00U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082F00AtanArgument_exact : q11EdgeS004G010082F00U / q11EdgeS004G010082Y = q11EdgeS004G010082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G010082F00U = N3.frac (229864008625951583229) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229864008625951583229 : Int) * 17226777373328521 * (19093929831250000000 : Int) = (76621336208650527743 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082F00U / q11EdgeS004G010082Y) = N3.frac (76621336208650527743) (19093929831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082F00AtanArgument = N3.frac (76621336208650527743) (19093929831250000000) := rfl
  have hInt10 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (76621336208650527743 : Int) * 19093929831250000000 = (76621336208650527743 : Int) * 19093929831250000000 := rfl
  have hBridge13 : (q11EdgeS004G010082F00U / q11EdgeS004G010082Y) = q11EdgeS004G010082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082F00LogK : Int := 3
def q11EdgeS004G010082F00LogDown : Rat := ((1039606739473 : Rat) / 1099511627776)
def q11EdgeS004G010082F00LogUp : Rat := ((519803369737 : Rat) / 549755813888)
def q11EdgeS004G010082F00LogY : Rat := ((-59904888303 : Rat) / 2139118367249)
theorem q11EdgeS004G010082F00LogK_exact : logRed q11EdgeS004G010082F00LogArgument = q11EdgeS004G010082F00LogK := by
  have hBridge1 : q11EdgeS004G010082F00LogArgument = N3.frac (56118665869197831743031490710891714066441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-588664619712430384525938255977692216839 : Int) * 56118665869197831743031490710891714066441 + (4452738401179849811847172296882102070825 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082F00LogArgument.num = (56118665869197831743031490710891714066441 : Int) ∧ q11EdgeS004G010082F00LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-588664619712430384525938255977692216839) (4452738401179849811847172296882102070825) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 56118665869197831743031490710891714066441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (56118665869197831743031490710891714066441 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 56118665869197831743031490710891714066441 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59352371734044699477563718409488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56118665869197831743031490710891714066441 : Int) * 1 * (59352371734044699477563718409488200000000 : Int) = (56118665869197831743031490710891714066441 : Int) * 7419046466755587434695464801186025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082F00LogArgument / pow2z (3 : Int)) = N3.frac (56118665869197831743031490710891714066441) (59352371734044699477563718409488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (59352371734044699477563718409488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59352371734044699477563718409488199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (56118665869197831743031490710891714066441 : Int) * 3 ≤ (4 : Int) * 59352371734044699477563718409488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69053489328585302681160401505277657800677 rfl
  have hBridge42 : (q11EdgeS004G010082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (59352371734044699477563718409488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59352371734044699477563718409488199999999 rfl
  have hInt45 : (2 : Int) * 59352371734044699477563718409488200000000 ≤ (56118665869197831743031490710891714066441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49651254139504096273967035313698742199323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G010082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 56118665869197831743031490710891714066441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G010082F00LogDown_exact : rdn (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK) = q11EdgeS004G010082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogArgument = N3.frac (56118665869197831743031490710891714066441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59352371734044699477563718409488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56118665869197831743031490710891714066441 : Int) * 1 * (59352371734044699477563718409488200000000 : Int) = (56118665869197831743031490710891714066441 : Int) * 7419046466755587434695464801186025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK) = N3.frac (56118665869197831743031490710891714066441) (59352371734044699477563718409488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (59352371734044699477563718409488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039606739473 : Int) * 59352371734044699477563718409488200000000 ≤ (56118665869197831743031490710891714066441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39504744842153883070438876995581525065216 rfl
  have hInt18 : (56118665869197831743031490710891714066441 : Int) * 1099511627776 < ((1039606739473 : Int)+1) * 59352371734044699477563718409488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19847626891890816407124841413906674934783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK)) = N3.frac (1039606739473) 1099511627776 := root129_rdn_cert (1039606739473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F00LogDown = N3.frac (1039606739473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039606739473 : Int) * 1099511627776 = (1039606739473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK)) = q11EdgeS004G010082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F00LogUp_exact : rup (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK) = q11EdgeS004G010082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogArgument = N3.frac (56118665869197831743031490710891714066441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59352371734044699477563718409488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56118665869197831743031490710891714066441 : Int) * 1 * (59352371734044699477563718409488200000000 : Int) = (56118665869197831743031490710891714066441 : Int) * 7419046466755587434695464801186025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK) = N3.frac (56118665869197831743031490710891714066441) (59352371734044699477563718409488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (59352371734044699477563718409488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039606739474 : Int)-1) * 59352371734044699477563718409488200000000 < (56118665869197831743031490710891714066441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39504744842153883070438876995581525065215 rfl
  have hInt18 : (56118665869197831743031490710891714066441 : Int) * 1099511627776 ≤ (1039606739474 : Int) * 59352371734044699477563718409488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19847626891890816407124841413906674934784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK)) = N3.frac (1039606739474) 1099511627776 := root129_rup_cert (1039606739474 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F00LogUp = N3.frac (519803369737) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039606739474 : Int) * 549755813888 = (519803369737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082F00LogArgument / pow2z q11EdgeS004G010082F00LogK)) = q11EdgeS004G010082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F00LogY_exact : logCoordinate q11EdgeS004G010082F00LogDown = q11EdgeS004G010082F00LogY := by
  have hBridge1 : q11EdgeS004G010082F00LogDown = N3.frac (1039606739473) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1039606739473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-59904888303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082F00LogDown - (1 : Rat)) = N3.frac (-59904888303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1039606739473 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2139118367249 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082F00LogDown + (1 : Rat)) = N3.frac (2139118367249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59904888303 : Int) * 1099511627776 * (2139118367249 : Int) = (-59904888303 : Int) * 1099511627776 * (2139118367249 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082F00LogDown - (1 : Rat)) / (q11EdgeS004G010082F00LogDown + (1 : Rat))) = N3.frac (-59904888303) (2139118367249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082F00LogDown = ((q11EdgeS004G010082F00LogDown - (1 : Rat)) / (q11EdgeS004G010082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082F00LogDown = N3.frac (-59904888303) (2139118367249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt23 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59904888303 : Int) * 2139118367249 = (-59904888303 : Int) * 2139118367249 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082F00LogDown = q11EdgeS004G010082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082F00LogH0 : Rat := ((772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052 : Rat) / 772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385)
def q11EdgeS004G010082F00LogH1 : Rat := ((168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089 : Rat) / 506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155)
def q11EdgeS004G010082F00LogH2 : Rat := ((7381472202506822733503935467610441021575013891965622259712444271872545171552 : Rat) / 36886685252493213072940525903702516389303848309915505408757841088088901340385)
def q11EdgeS004G010082F00LogH3 : Rat := ((230460738406849254170177098798097926191152310916855 : Rat) / 1612241114703933484688130981175980047884165885512077)
def q11EdgeS004G010082F00LogH4 : Rat := ((50366398640905658150086292 : Rat) / 453006911521100735946972099)
def q11EdgeS004G010082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F00LogP1 : Rat := ((3588595642594906219809 : Rat) / 4575827389102027635828001)
def q11EdgeS004G010082F00LogP2 : Rat := ((12878018686051147899964456355123434223996481 : Rat) / 20938196294856279021923778976311429193300855656001)
def q11EdgeS004G010082F00LogP3 : Rat := ((46214001742018928958058253585688184043995672263723605868228492129 : Rat) / 95809572084397956033611755594032510102087917688092221840929457371659484001)
def q11EdgeS004G010082F00LogP4 : Rat := ((165843365278282533818986471461892849580650882985870142641617873203827123445931500383361 : Rat) / 438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001)
def q11EdgeS004G010082F00LogP5 : Rat := ((595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049 : Rat) / 2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001)
def q11EdgeS004G010082F00LogP6 : Rat := ((2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641 : Rat) / 9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001)
theorem q11EdgeS004G010082F00LogH6_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 6 0 = q11EdgeS004G010082F00LogH6 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082F00LogH5_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 5 1 = q11EdgeS004G010082F00LogH5 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3588595642594906219809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4575827389102027635828001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH6)) = q11EdgeS004G010082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 5 0 q11EdgeS004G010082F00LogH6 q11EdgeS004G010082F00LogH5 q11EdgeS004G010082F00LogH6_exact hBridge32
theorem q11EdgeS004G010082F00LogH4_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 4 2 = q11EdgeS004G010082F00LogH4 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH4 = N3.frac (50366398640905658150086292) (453006911521100735946972099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50334101280122303994108011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3588595642594906219809 : Int) * (1 : Int) * (50334101280122303994108011 : Int) = (3588595642594906219809 : Int) * 4575827389102027635828001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH5) = N3.frac (3588595642594906219809) (50334101280122303994108011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50334101280122303994108011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453006911521100735946972099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50334101280122303994108011 + (3588595642594906219809 : Int) * 9) * (453006911521100735946972099 : Int) = (50366398640905658150086292 : Int) * 9 * 50334101280122303994108011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH5)) = N3.frac (50366398640905658150086292) (453006911521100735946972099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453006911521100735946972099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453006911521100735946972099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50366398640905658150086292 : Int) * 453006911521100735946972099 = (50366398640905658150086292 : Int) * 453006911521100735946972099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH5)) = q11EdgeS004G010082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 4 1 q11EdgeS004G010082F00LogH5 q11EdgeS004G010082F00LogH4 q11EdgeS004G010082F00LogH5_exact hBridge32
theorem q11EdgeS004G010082F00LogH3_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 3 3 = q11EdgeS004G010082F00LogH3 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH3 = N3.frac (230460738406849254170177098798097926191152310916855) (1612241114703933484688130981175980047884165885512077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F00LogH4 = N3.frac (50366398640905658150086292) (453006911521100735946972099) := rfl
  have hInt19 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453006911521100735946972099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230320159243419069241161568739425721126309412216011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3588595642594906219809 : Int) * (50366398640905658150086292 : Int) * (230320159243419069241161568739425721126309412216011 : Int) = (20082737632883561287932865524600723548985528692 : Int) * 4575827389102027635828001 * 453006911521100735946972099 := rfl
  have hBridge23 : ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH4) = N3.frac (20082737632883561287932865524600723548985528692) (230320159243419069241161568739425721126309412216011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230320159243419069241161568739425721126309412216011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1612241114703933484688130981175980047884165885512077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230320159243419069241161568739425721126309412216011 + (20082737632883561287932865524600723548985528692 : Int) * 7) * (1612241114703933484688130981175980047884165885512077 : Int) = (230460738406849254170177098798097926191152310916855 : Int) * 7 * 230320159243419069241161568739425721126309412216011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH4)) = N3.frac (230460738406849254170177098798097926191152310916855) (1612241114703933484688130981175980047884165885512077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1612241114703933484688130981175980047884165885512077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1612241114703933484688130981175980047884165885512077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230460738406849254170177098798097926191152310916855 : Int) * 1612241114703933484688130981175980047884165885512077 = (230460738406849254170177098798097926191152310916855 : Int) * 1612241114703933484688130981175980047884165885512077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH4)) = q11EdgeS004G010082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 3 2 q11EdgeS004G010082F00LogH4 q11EdgeS004G010082F00LogH3 q11EdgeS004G010082F00LogH4_exact hBridge32
theorem q11EdgeS004G010082F00LogH2_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 2 4 = q11EdgeS004G010082F00LogH2 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH2 = N3.frac (7381472202506822733503935467610441021575013891965622259712444271872545171552) (36886685252493213072940525903702516389303848309915505408757841088088901340385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F00LogH3 = N3.frac (230460738406849254170177098798097926191152310916855) (1612241114703933484688130981175980047884165885512077) := rfl
  have hInt19 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1612241114703933484688130981175980047884165885512077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7377337050498642614588105180740503277860769661983101081751568217617780268077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3588595642594906219809 : Int) * (230460738406849254170177098798097926191152310916855 : Int) * (7377337050498642614588105180740503277860769661983101081751568217617780268077 : Int) = (827030401636023783166057373987548742848845996504235592175210850952980695 : Int) * 4575827389102027635828001 * 1612241114703933484688130981175980047884165885512077 := rfl
  have hBridge23 : ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH3) = N3.frac (827030401636023783166057373987548742848845996504235592175210850952980695) (7377337050498642614588105180740503277860769661983101081751568217617780268077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7377337050498642614588105180740503277860769661983101081751568217617780268077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36886685252493213072940525903702516389303848309915505408757841088088901340385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7377337050498642614588105180740503277860769661983101081751568217617780268077 + (827030401636023783166057373987548742848845996504235592175210850952980695 : Int) * 5) * (36886685252493213072940525903702516389303848309915505408757841088088901340385 : Int) = (7381472202506822733503935467610441021575013891965622259712444271872545171552 : Int) * 5 * 7377337050498642614588105180740503277860769661983101081751568217617780268077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH3)) = N3.frac (7381472202506822733503935467610441021575013891965622259712444271872545171552) (36886685252493213072940525903702516389303848309915505408757841088088901340385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36886685252493213072940525903702516389303848309915505408757841088088901340385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36886685252493213072940525903702516389303848309915505408757841088088901340385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7381472202506822733503935467610441021575013891965622259712444271872545171552 : Int) * 36886685252493213072940525903702516389303848309915505408757841088088901340385 = (7381472202506822733503935467610441021575013891965622259712444271872545171552 : Int) * 36886685252493213072940525903702516389303848309915505408757841088088901340385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH3)) = q11EdgeS004G010082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 2 3 q11EdgeS004G010082F00LogH3 q11EdgeS004G010082F00LogH2 q11EdgeS004G010082F00LogH3_exact hBridge32
theorem q11EdgeS004G010082F00LogH1_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 1 5 = q11EdgeS004G010082F00LogH1 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH1 = N3.frac (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089) (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F00LogH2 = N3.frac (7381472202506822733503935467610441021575013891965622259712444271872545171552) (36886685252493213072940525903702516389303848309915505408757841088088901340385) := rfl
  have hInt19 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36886685252493213072940525903702516389303848309915505408757841088088901340385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168787104671544286205617585857358788273616769619153728137491171490530375628132933257051509938215120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3588595642594906219809 : Int) * (7381472202506822733503935467610441021575013891965622259712444271872545171552 : Int) * (168787104671544286205617585857358788273616769619153728137491171490530375628132933257051509938215120385 : Int) = (26489118981851409261337297454836151265782931055161826580818198742317633439214920890243595725673568 : Int) * 4575827389102027635828001 * 36886685252493213072940525903702516389303848309915505408757841088088901340385 := rfl
  have hBridge23 : ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH2) = N3.frac (26489118981851409261337297454836151265782931055161826580818198742317633439214920890243595725673568) (168787104671544286205617585857358788273616769619153728137491171490530375628132933257051509938215120385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168787104671544286205617585857358788273616769619153728137491171490530375628132933257051509938215120385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168787104671544286205617585857358788273616769619153728137491171490530375628132933257051509938215120385 + (26489118981851409261337297454836151265782931055161826580818198742317633439214920890243595725673568 : Int) * 3) * (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 : Int) = (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089 : Int) * 3 * 168787104671544286205617585857358788273616769619153728137491171490530375628132933257051509938215120385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH2)) = N3.frac (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089) (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089 : Int) * 506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 = (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089 : Int) * 506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH2)) = q11EdgeS004G010082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 1 4 q11EdgeS004G010082F00LogH2 q11EdgeS004G010082F00LogH1 q11EdgeS004G010082F00LogH2_exact hBridge32
theorem q11EdgeS004G010082F00LogH0_exact : hsum (q11EdgeS004G010082F00LogY ^ 2) 0 6 = q11EdgeS004G010082F00LogH0 := by
  have hBridge1 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt2 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge6 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge8 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F00LogH0 = N3.frac (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052) (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F00LogH1 = N3.frac (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089) (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155) := rfl
  have hInt19 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3588595642594906219809 : Int) * (168866572028489840433401597749723296727414118412319213617233626086757328528450578019722240725392141089 : Int) * (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) = (201997948187125838412717824314563525359446618198522614328013591620147625540011529694514756398403713177046894277471258210667 : Int) * 4575827389102027635828001 * 506361314014632858616852757572076364820850308857461184412473514471591126884398799771154529814645361155 := rfl
  have hBridge23 : ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH1) = N3.frac (201997948187125838412717824314563525359446618198522614328013591620147625540011529694514756398403713177046894277471258210667) (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 + (201997948187125838412717824314563525359446618198522614328013591620147625540011529694514756398403713177046894277471258210667 : Int) * 1) * (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) = (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052 : Int) * 1 * 772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH1)) = N3.frac (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052) (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052 : Int) * 772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 = (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052 : Int) * 772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F00LogY ^ 2) * q11EdgeS004G010082F00LogH1)) = q11EdgeS004G010082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 0 5 q11EdgeS004G010082F00LogH1 q11EdgeS004G010082F00LogH0 q11EdgeS004G010082F00LogH1_exact hBridge32
theorem q11EdgeS004G010082F00LogP0_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F00LogP0 := by
  have hBridge1 : q11EdgeS004G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082F00LogP1_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F00LogP1 := by
  have hBridge1 : q11EdgeS004G010082F00LogP1 = N3.frac (3588595642594906219809) (4575827389102027635828001) := rfl
  have hBridge2 : q11EdgeS004G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt4 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge8 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge10 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3588595642594906219809 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 1 * 4575827389102027635828001 := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogP0 * (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3588595642594906219809 : Int) * 4575827389102027635828001 = (3588595642594906219809 : Int) * 4575827389102027635828001 := rfl
  have hBridge19 : (q11EdgeS004G010082F00LogP0 * (q11EdgeS004G010082F00LogY ^ 2)) = q11EdgeS004G010082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 0 q11EdgeS004G010082F00LogP0 q11EdgeS004G010082F00LogP1 q11EdgeS004G010082F00LogP0_exact hBridge19
theorem q11EdgeS004G010082F00LogP2_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F00LogP2 := by
  have hBridge1 : q11EdgeS004G010082F00LogP2 = N3.frac (12878018686051147899964456355123434223996481) (20938196294856279021923778976311429193300855656001) := rfl
  have hBridge2 : q11EdgeS004G010082F00LogP1 = N3.frac (3588595642594906219809) (4575827389102027635828001) := rfl
  have hBridge3 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt4 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge8 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge10 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge9.trans hBridge8
  have hInt11 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20938196294856279021923778976311429193300855656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3588595642594906219809 : Int) * (3588595642594906219809 : Int) * (20938196294856279021923778976311429193300855656001 : Int) = (12878018686051147899964456355123434223996481 : Int) * 4575827389102027635828001 * 4575827389102027635828001 := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogP1 * (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (12878018686051147899964456355123434223996481) (20938196294856279021923778976311429193300855656001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20938196294856279021923778976311429193300855656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20938196294856279021923778976311429193300855656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12878018686051147899964456355123434223996481 : Int) * 20938196294856279021923778976311429193300855656001 = (12878018686051147899964456355123434223996481 : Int) * 20938196294856279021923778976311429193300855656001 := rfl
  have hBridge19 : (q11EdgeS004G010082F00LogP1 * (q11EdgeS004G010082F00LogY ^ 2)) = q11EdgeS004G010082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 1 q11EdgeS004G010082F00LogP1 q11EdgeS004G010082F00LogP2 q11EdgeS004G010082F00LogP1_exact hBridge19
theorem q11EdgeS004G010082F00LogP3_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F00LogP3 := by
  have hBridge1 : q11EdgeS004G010082F00LogP3 = N3.frac (46214001742018928958058253585688184043995672263723605868228492129) (95809572084397956033611755594032510102087917688092221840929457371659484001) := rfl
  have hBridge2 : q11EdgeS004G010082F00LogP2 = N3.frac (12878018686051147899964456355123434223996481) (20938196294856279021923778976311429193300855656001) := rfl
  have hBridge3 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt4 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge8 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge10 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge9.trans hBridge8
  have hInt11 : (20938196294856279021923778976311429193300855656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95809572084397956033611755594032510102087917688092221840929457371659484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12878018686051147899964456355123434223996481 : Int) * (3588595642594906219809 : Int) * (95809572084397956033611755594032510102087917688092221840929457371659484001 : Int) = (46214001742018928958058253585688184043995672263723605868228492129 : Int) * 20938196294856279021923778976311429193300855656001 * 4575827389102027635828001 := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogP2 * (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (46214001742018928958058253585688184043995672263723605868228492129) (95809572084397956033611755594032510102087917688092221840929457371659484001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95809572084397956033611755594032510102087917688092221840929457371659484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95809572084397956033611755594032510102087917688092221840929457371659484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46214001742018928958058253585688184043995672263723605868228492129 : Int) * 95809572084397956033611755594032510102087917688092221840929457371659484001 = (46214001742018928958058253585688184043995672263723605868228492129 : Int) * 95809572084397956033611755594032510102087917688092221840929457371659484001 := rfl
  have hBridge19 : (q11EdgeS004G010082F00LogP2 * (q11EdgeS004G010082F00LogY ^ 2)) = q11EdgeS004G010082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 2 q11EdgeS004G010082F00LogP2 q11EdgeS004G010082F00LogP3 q11EdgeS004G010082F00LogP2_exact hBridge19
theorem q11EdgeS004G010082F00LogP4_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F00LogP4 := by
  have hBridge1 : q11EdgeS004G010082F00LogP4 = N3.frac (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361) (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001) := rfl
  have hBridge2 : q11EdgeS004G010082F00LogP3 = N3.frac (46214001742018928958058253585688184043995672263723605868228492129) (95809572084397956033611755594032510102087917688092221840929457371659484001) := rfl
  have hBridge3 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt4 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge8 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge10 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge9.trans hBridge8
  have hInt11 : (95809572084397956033611755594032510102087917688092221840929457371659484001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46214001742018928958058253585688184043995672263723605868228492129 : Int) * (3588595642594906219809 : Int) * (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 : Int) = (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361 : Int) * 95809572084397956033611755594032510102087917688092221840929457371659484001 * 4575827389102027635828001 := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogP3 * (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361) (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361 : Int) * 438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 = (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361 : Int) * 438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 := rfl
  have hBridge19 : (q11EdgeS004G010082F00LogP3 * (q11EdgeS004G010082F00LogY ^ 2)) = q11EdgeS004G010082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 3 q11EdgeS004G010082F00LogP3 q11EdgeS004G010082F00LogP4 q11EdgeS004G010082F00LogP3_exact hBridge19
theorem q11EdgeS004G010082F00LogP5_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F00LogP5 := by
  have hBridge1 : q11EdgeS004G010082F00LogP5 = N3.frac (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049) (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001) := rfl
  have hBridge2 : q11EdgeS004G010082F00LogP4 = N3.frac (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361) (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001) := rfl
  have hBridge3 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt4 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge8 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge10 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge9.trans hBridge8
  have hInt11 : (438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165843365278282533818986471461892849580650882985870142641617873203827123445931500383361 : Int) * (3588595642594906219809 : Int) * (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 : Int) = (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049 : Int) * 438408064081933210923682041187944904606796804205594099058418627248130845787358268200133792047312001 * 4575827389102027635828001 := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogP4 * (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049) (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049 : Int) * 2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 = (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049 : Int) * 2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 := rfl
  have hBridge19 : (q11EdgeS004G010082F00LogP4 * (q11EdgeS004G010082F00LogY ^ 2)) = q11EdgeS004G010082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 4 q11EdgeS004G010082F00LogP4 q11EdgeS004G010082F00LogP5 q11EdgeS004G010082F00LogP4_exact hBridge19
theorem q11EdgeS004G010082F00LogP6_exact : (q11EdgeS004G010082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F00LogP6 := by
  have hBridge1 : q11EdgeS004G010082F00LogP6 = N3.frac (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641) (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001) := rfl
  have hBridge2 : q11EdgeS004G010082F00LogP5 = N3.frac (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049) (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001) := rfl
  have hBridge3 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hInt4 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge8 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge10 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge9.trans hBridge8
  have hInt11 : (2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595144777990920067625638695863229491085191419346377609128510268928047099307044874667012116606582926832198049 : Int) * (3588595642594906219809 : Int) * (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 : Int) = (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641 : Int) * 2006079627229306864919508680001628615855171355154619517306278245965701122202072263732093404559454428918343420518114019140001 * 4575827389102027635828001 := rfl
  have hBridge15 : (q11EdgeS004G010082F00LogP5 * (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641) (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641 : Int) * 9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 = (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641 : Int) * 9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 := rfl
  have hBridge19 : (q11EdgeS004G010082F00LogP5 * (q11EdgeS004G010082F00LogY ^ 2)) = q11EdgeS004G010082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00LogY ^ 2) 5 q11EdgeS004G010082F00LogP5 q11EdgeS004G010082F00LogP6 q11EdgeS004G010082F00LogP5_exact hBridge19
def q11EdgeS004G010082F00LogPositive : QI := ⟨((2224771554783 : Rat) / 1099511627776), ((2224771554785 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F00LogPositive_exact : logPos q11EdgeS004G010082F00LogArgument q11EdgeS004G010082F00LogK = q11EdgeS004G010082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082F00LogArgument q11EdgeS004G010082F00LogK q11EdgeS004G010082F00LogDown q11EdgeS004G010082F00LogUp q11EdgeS004G010082F00LogY q11EdgeS004G010082F00LogH0 q11EdgeS004G010082F00LogP6 q11EdgeS004G010082F00LogPositive
    q11EdgeS004G010082F00LogDown_exact q11EdgeS004G010082F00LogUp_exact q11EdgeS004G010082F00LogY_exact q11EdgeS004G010082F00LogH0_exact q11EdgeS004G010082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F00LogDown = N3.frac (1039606739473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F00LogUp = N3.frac (519803369737) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082F00LogY = N3.frac (-59904888303) (2139118367249) := rfl
  have hBridge7 : q11EdgeS004G010082F00LogH0 = N3.frac (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052) (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385) := rfl
  have hBridge8 : q11EdgeS004G010082F00LogP6 = N3.frac (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641) (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1039606739473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039606739472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2139118367249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139118367248 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59904888303 : Int) * 1 < (0 : Int) * 2139118367249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59904888302 rfl
  have hBridge16 : q11EdgeS004G010082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082F00LogY) = N3.frac (59904888303) (2139118367249) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59904888303) (2139118367249))
  have hInt18 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59904888303 : Int) * (772542654431470268832423559624941580629600418352727036777245138288415079673337833066550475511788358846739263793751368627111052 : Int) * (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) = (-46279081423020354422471715564117785960516481476942184393589043101217293946732148617035766201045218396489597493329127766960466027636824756 : Int) * 2139118367249 * 772340656483283142994010841800627017104240971734528514162917124696794932047797821536855960755389955133562216899473897368900385 := rfl
  have hBridge22 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0) = N3.frac (-46279081423020354422471715564117785960516481476942184393589043101217293946732148617035766201045218396489597493329127766960466027636824756) (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46279081423020354422471715564117785960516481476942184393589043101217293946732148617035766201045218396489597493329127766960466027636824756 : Int) * (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) = (-92558162846040708844943431128235571921032962953884368787178086202434587893464297234071532402090436792979194986658255533920932055273649512 : Int) * 1 * 1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) = N3.frac (-92558162846040708844943431128235571921032962953884368787178086202434587893464297234071532402090436792979194986658255533920932055273649512) (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19635981655404101794688542316777949422734587855805701855338277617535130247982551059520198963340968747927934353084808949146707078777074384600257573384880541399249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59904888303 : Int) * (2135733957011328600365357110598396138479422280826343269067468182071559247119624947593937572606459685664852945768724634597014952641 : Int) * (19635981655404101794688542316777949422734587855805701855338277617535130247982551059520198963340968747927934353084808949146707078777074384600257573384880541399249 : Int) = (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * 2139118367249 * 9179474102995448097633334817917184034479008814578809448606896125459715204597222727495514278941528854850645891456177713317777719853006961889574968001 := rfl
  have hBridge32 : ((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) = N3.frac (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223) (19635981655404101794688542316777949422734587855805701855338277617535130247982551059520198963340968747927934353084808949146707078777074384600257573384880541399249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2139118367249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59904888303 : Int) * (-59904888303 : Int) * (4575827389102027635828001 : Int) = (3588595642594906219809 : Int) * 2139118367249 * 2139118367249 := rfl
  have hBridge37 : (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) = N3.frac (3588595642594906219809) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082F00LogY ^ 2) = (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogY) := pow_two q11EdgeS004G010082F00LogY
  have hBridge39 : (q11EdgeS004G010082F00LogY ^ 2) = N3.frac (3588595642594906219809) (4575827389102027635828001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4575827389102027635828001 - (3588595642594906219809 : Int) * 1) * (4575827389102027635828001 : Int) = (4572238793459432729608192 : Int) * 1 * 4575827389102027635828001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2)) = N3.frac (4572238793459432729608192) (4575827389102027635828001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19635981655404101794688542316777949422734587855805701855338277617535130247982551059520198963340968747927934353084808949146707078777074384600257573384880541399249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4575827389102027635828001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19620582123862662897271215095289094290311618036073453400855192187144699867793212273410505832383022496915965388391343313279028602259487992491069604843141420023808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4572238793459432729608192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * 4575827389102027635828001 * (19620582123862662897271215095289094290311618036073453400855192187144699867793212273410505832383022496915965388391343313279028602259487992491069604843141420023808 : Int) = (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * 19635981655404101794688542316777949422734587855805701855338277617535130247982551059520198963340968747927934353084808949146707078777074384600257573384880541399249 * (4572238793459432729608192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))) = N3.frac (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223) (19620582123862662897271215095289094290311618036073453400855192187144699867793212273410505832383022496915965388391343313279028602259487992491069604843141420023808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19620582123862662897271215095289094290311618036073453400855192187144699867793212273410505832383022496915965388391343313279028602259487992491069604843141420023808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * (9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 : Int) = (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * 1 * 19620582123862662897271215095289094290311618036073453400855192187144699867793212273410505832383022496915965388391343313279028602259487992491069604843141420023808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2)))) = N3.frac (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223) (9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G010082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G010082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((519803369737 : Int) * 1099511627776 - (1039606739473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082F00LogUp - q11EdgeS004G010082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039606739473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1039606739473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1039606739473 : Int) = (1 : Int) * 1099511627776 * (1039606739473 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082F00LogUp - q11EdgeS004G010082F00LogDown) / q11EdgeS004G010082F00LogDown) = N3.frac (1) (1039606739473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-92558162846040708844943431128235571921032962953884368787178086202434587893464297234071532402090436792979194986658255533920932055273649512 : Int) * 9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 - (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * 1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865) * (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) = (-211599011408001432470229548884994034145339225878315827509979121739522545041197081589741352187029365769105194409075104174139488026287298878683143090568611691417007 : Int) * 1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 * 9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) = N3.frac (-211599011408001432470229548884994034145339225878315827509979121739522545041197081589741352187029365769105194409075104174139488026287298878683143090568611691417007) (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-211599011408001432470229548884994034145339225878315827509979121739522545041197081589741352187029365769105194409075104174139488026287298878683143090568611691417007 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040) * (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 : Int) = (728833465108862264796213065250041267557023519292849452460188859862306982628997576279149290930988159484132903955627442558788594623445062624371918227354591396343296577703414880129 : Int) * 3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogK : Rat) * L2.lo)) = N3.frac (728833465108862264796213065250041267557023519292849452460188859862306982628997576279149290930988159484132903955627442558788594623445062624371918227354591396343296577703414880129) (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-92558162846040708844943431128235571921032962953884368787178086202434587893464297234071532402090436792979194986658255533920932055273649512 : Int) * 9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 + (127940904139687843510516042701103738166556311996871592073422556418003223851747906964867058886944920046025506009195965706298670155179939858223 : Int) * 1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865) * (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) = (-211599011408001432371715052697434394642241872998465949121730761501931419144661713147878869821183477406157559066127515738699848399206405284833167071080058000585297 : Int) * 1652128084056541423104313465298361304012461143490213794693013251764309709225463180031978410647962981501600975135159398506856788591727490865 * 9810291061931331448635607547644547145155809018036726700427596093572349933896606136705252916191511248457982694195671656639514301129743996245534802421570710011904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) = N3.frac (-211599011408001432371715052697434394642241872998465949121730761501931419144661713147878869821183477406157559066127515738699848399206405284833167071080058000585297) (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039606739473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-211599011408001432371715052697434394642241872998465949121730761501931419144661713147878869821183477406157559066127515738699848399206405284833167071080058000585297 : Int) * 1039606739473 + (1 : Int) * 3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040) * (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) = (-211599011404368364293724148670758004175687559944705726817597010951273089403338283003295889290654449562107096768748684808858072375483406941789554670742489360052817 : Int) * 3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 * 1039606739473 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogUp - q11EdgeS004G010082F00LogDown) / q11EdgeS004G010082F00LogDown)) = N3.frac (-211599011404368364293724148670758004175687559944705726817597010951273089403338283003295889290654449562107096768748684808858072375483406941789554670742489360052817) (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-211599011404368364293724148670758004175687559944705726817597010951273089403338283003295889290654449562107096768748684808858072375483406941789554670742489360052817 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040) * (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 : Int) = (728833465109208741178262271639541572522312233954556334235571576060663789858693151237428092569593801449511919378308069891213748895772475487179404517106691067423674413625361803391 : Int) * 3776962058843562607724708905843150650884986471944139779664624496025354724550193362631522372733731830656323337265333587806213005934951438554530898932304723354583040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogUp - q11EdgeS004G010082F00LogDown) / q11EdgeS004G010082F00LogDown)) + ((q11EdgeS004G010082F00LogK : Rat) * L2.hi)) = N3.frac (728833465109208741178262271639541572522312233954556334235571576060663789858693151237428092569593801449511919378308069891213748895772475487179404517106691067423674413625361803391) (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2224771554783 : Int) * 360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 ≤ (728833465108862264796213065250041267557023519292849452460188859862306982628997576279149290930988159484132903955627442558788594623445062624371918227354591396343296577703414880129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144995299110928568597380106467447193873472964025707676504083524696054151250207200729491230724551774353946810765352915387501031242307814687319302802989700624611762604496706863104 rfl
  have hInt115 : (728833465108862264796213065250041267557023519292849452460188859862306982628997576279149290930988159484132903955627442558788594623445062624371918227354591396343296577703414880129 : Int) * 1099511627776 < ((2224771554783 : Int)+1) * 360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215203871845069147135643432679276615453174457996552968376652301417203707460100241232896080517907697411220743829195652175194758660851464044458927762301200879388237395503293136895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogK : Rat) * L2.lo))) = N3.frac (2224771554783) 1099511627776 := root129_rdn_cert (2224771554783 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2224771554785 : Int)-1) * 360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 < (728833465109208741178262271639541572522312233954556334235571576060663789858693151237428092569593801449511919378308069891213748895772475487179404517106691067423674413625361803391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165750938967793036712816754953733220042956297435686124254883312155623039861248235665009399773429386772564483826422387479439750151407955719674969101079226028263869883373286588415 rfl
  have hInt119 : (728833465109208741178262271639541572522312233954556334235571576060663789858693151237428092569593801449511919378308069891213748895772475487179404517106691067423674413625361803391 : Int) * 1099511627776 ≤ (2224771554785 : Int) * 360199170955997715733023539146723809326647422022260644880735826113257858710307441962387311242459471765167554594548567562695789903159278731778230565290901504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194448231988204679020206784192990589283691124586574520625852513957634818849059206297377911469030084992603070768126180083256039751751323012103261464211675475736130116626713411584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogUp - q11EdgeS004G010082F00LogDown) / q11EdgeS004G010082F00LogDown)) + ((q11EdgeS004G010082F00LogK : Rat) * L2.hi))) = N3.frac (2224771554785) 1099511627776 := root129_rup_cert (2224771554785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082F00LogPositive.lo = N3.frac (2224771554783) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G010082F00LogPositive.hi = N3.frac (2224771554785) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2224771554783 : Int) * 1099511627776 = (2224771554783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogK : Rat) * L2.lo))) = q11EdgeS004G010082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2224771554785 : Int) * 1099511627776 = (2224771554785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082F00LogY * q11EdgeS004G010082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F00LogY) * q11EdgeS004G010082F00LogP6) / ((1 : Rat) - (q11EdgeS004G010082F00LogY ^ 2))))) + ((q11EdgeS004G010082F00LogUp - q11EdgeS004G010082F00LogDown) / q11EdgeS004G010082F00LogDown)) + ((q11EdgeS004G010082F00LogK : Rat) * L2.hi))) = q11EdgeS004G010082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082F00LogValue : QI := ⟨((2224771554783 : Rat) / 1099511627776), ((2224771554785 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F00LogValue_exact : logI q11EdgeS004G010082F00LogArgument = q11EdgeS004G010082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082F00LogArgument q11EdgeS004G010082F00LogK q11EdgeS004G010082F00LogPositive q11EdgeS004G010082F00LogValue q11EdgeS004G010082F00LogK_exact q11EdgeS004G010082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F00LogArgument = N3.frac (56118665869197831743031490710891714066441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (56118665869197831743031490710891714066441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56118665869197831743031490710891714066440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F00LogPositive.lo = N3.frac (2224771554783) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G010082F00LogPositive.hi = N3.frac (2224771554785) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082F00LogValue.lo = N3.frac (2224771554783) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G010082F00LogValue.hi = N3.frac (2224771554785) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2224771554783 : Int) * 1099511627776 = (2224771554783 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G010082F00LogPositive.lo = q11EdgeS004G010082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2224771554785 : Int) * 1099511627776 = (2224771554785 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082F00LogPositive.hi = q11EdgeS004G010082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082F00AtanMagnitude : Rat := ((76621336208650527743 : Rat) / 19093929831250000000)
def q11EdgeS004G010082F00AtanReduced : Rat := ((19093929831250000000 : Rat) / 76621336208650527743)
def q11EdgeS004G010082F00AtanRatio : Rat := ((-245616883650527743 : Rat) / 325579274665852110972)
def q11EdgeS004G010082F00AtanDown : Rat := ((-829471163 : Rat) / 1099511627776)
def q11EdgeS004G010082F00AtanUp : Rat := ((-414735581 : Rat) / 549755813888)
def q11EdgeS004G010082F00AtanIndex : Nat := 1
theorem q11EdgeS004G010082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082F00AtanArgument = q11EdgeS004G010082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082F00AtanArgument = N3.frac (76621336208650527743) (19093929831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (0 : Int) * 19093929831250000000 ≤ (76621336208650527743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76621336208650527743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082F00AtanMagnitude = N3.frac (76621336208650527743) (19093929831250000000) := rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76621336208650527743 : Int) * 19093929831250000000 = (76621336208650527743 : Int) * 19093929831250000000 := rfl
  have hBridge11 : q11EdgeS004G010082F00AtanArgument = q11EdgeS004G010082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082F00AtanMagnitude = q11EdgeS004G010082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G010082F00AtanMagnitude = N3.frac (76621336208650527743) (19093929831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (1 : Int) * 19093929831250000000 < (76621336208650527743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57527406377400527742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19093929831250000000 * (76621336208650527743 : Int) = (19093929831250000000 : Int) * 1 * (76621336208650527743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082F00AtanMagnitude) = N3.frac (19093929831250000000) (76621336208650527743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082F00AtanReduced = N3.frac (19093929831250000000) (76621336208650527743) := rfl
  have hInt14 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19093929831250000000 : Int) * 76621336208650527743 = (19093929831250000000 : Int) * 76621336208650527743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082F00AtanMagnitude) = q11EdgeS004G010082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082F00AtanIndex_exact : atIdx q11EdgeS004G010082F00AtanReduced = q11EdgeS004G010082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G010082F00AtanReduced = N3.frac (19093929831250000000) (76621336208650527743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (76621336208650527743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76621336208650527742 rfl
  have hInt12 : (1 : Int) * 76621336208650527743 ≤ (19093929831250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76130102441349472257 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (76621336208650527743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76621336208650527742 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (19093929831250000000 : Int) * 8 < (3 : Int) * 76621336208650527743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77112569975951583228 rfl
  have hBridge25 : q11EdgeS004G010082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082F00AtanIndex]
theorem q11EdgeS004G010082F00AtanRatio_exact : (q11EdgeS004G010082F00AtanReduced - (q11EdgeS004G010082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082F00AtanReduced * ((q11EdgeS004G010082F00AtanIndex : Rat) / 4)) = q11EdgeS004G010082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G010082F00AtanReduced = N3.frac (19093929831250000000) (76621336208650527743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (306485344834602110972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19093929831250000000 : Int) * 4 - (1 : Int) * 76621336208650527743) * (306485344834602110972 : Int) = (-245616883650527743 : Int) * 76621336208650527743 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082F00AtanReduced - ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-245616883650527743) (306485344834602110972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19093929831250000000 : Int) * (1 : Int) * (76621336208650527743 : Int) = (4773482457812500000 : Int) * 76621336208650527743 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082F00AtanReduced * ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4773482457812500000) (76621336208650527743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 76621336208650527743 + (4773482457812500000 : Int) * 1) * (76621336208650527743 : Int) = (81394818666463027743 : Int) * 1 * 76621336208650527743 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082F00AtanReduced * ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (81394818666463027743) (76621336208650527743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (306485344834602110972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76621336208650527743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325579274665852110972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81394818666463027743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-245616883650527743 : Int) * 76621336208650527743 * (325579274665852110972 : Int) = (-245616883650527743 : Int) * 306485344834602110972 * (81394818666463027743 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F00AtanReduced - ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F00AtanReduced * ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-245616883650527743) (325579274665852110972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082F00AtanRatio = N3.frac (-245616883650527743) (325579274665852110972) := rfl
  have hInt35 : (325579274665852110972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (325579274665852110972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-245616883650527743 : Int) * 325579274665852110972 = (-245616883650527743 : Int) * 325579274665852110972 := rfl
  have hBridge38 : ((q11EdgeS004G010082F00AtanReduced - ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F00AtanReduced * ((q11EdgeS004G010082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082F00AtanDown_exact : rdn q11EdgeS004G010082F00AtanRatio = q11EdgeS004G010082F00AtanDown := by
  have hBridge1 : q11EdgeS004G010082F00AtanRatio = N3.frac (-245616883650527743) (325579274665852110972) := rfl
  have hInt2 : 0 < (325579274665852110972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-829471163 : Int) * 325579274665852110972 ≤ (-245616883650527743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53920627046572510868 rfl
  have hInt4 : (-245616883650527743 : Int) * 1099511627776 < ((-829471163 : Int)+1) * 325579274665852110972 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271658647619279600103 rfl
  have hBridge5 : (rdn q11EdgeS004G010082F00AtanRatio) = N3.frac (-829471163) 1099511627776 := root129_rdn_cert (-829471163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-829471163 : Int) * 1099511627776 = (-829471163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082F00AtanRatio) = q11EdgeS004G010082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082F00AtanUp_exact : rup q11EdgeS004G010082F00AtanRatio = q11EdgeS004G010082F00AtanUp := by
  have hBridge1 : q11EdgeS004G010082F00AtanRatio = N3.frac (-245616883650527743) (325579274665852110972) := rfl
  have hInt2 : 0 < (325579274665852110972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-829471162 : Int)-1) * 325579274665852110972 < (-245616883650527743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53920627046572510867 rfl
  have hInt4 : (-245616883650527743 : Int) * 1099511627776 ≤ (-829471162 : Int) * 325579274665852110972 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271658647619279600104 rfl
  have hBridge5 : (rup q11EdgeS004G010082F00AtanRatio) = N3.frac (-829471162) 1099511627776 := root129_rup_cert (-829471162 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F00AtanUp = N3.frac (-414735581) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-829471162 : Int) * 549755813888 = (-414735581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082F00AtanRatio) = q11EdgeS004G010082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082F00AtanH0 : Rat := ((8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G010082F00AtanH1 : Rat := ((2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G010082F00AtanH2 : Rat := ((1224424518146430512369524126700444130999460253898755572822791341854397532013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082F00AtanH3 : Rat := ((144688598049648882346802144783584068364519941686479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082F00AtanH4 : Rat := ((13298177823559228684614815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F00AtanP1 : Rat := ((688022410248572569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082F00AtanP2 : Rat := ((473374837004255096028330902059259761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082F00AtanP3 : Rat := ((325692496306692770758297608663389772686201599030096009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082F00AtanP4 : Rat := ((224083736308805079777679082130940424824928049955475480966380563273777121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082F00AtanP5 : Rat := ((154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082F00AtanP6 : Rat := ((106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082F00AtanH6_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 6 0 = q11EdgeS004G010082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082F00AtanH5_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 5 1 = q11EdgeS004G010082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-688022410248572569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH6)) = q11EdgeS004G010082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F00AtanDown ^ 2) 5 0 q11EdgeS004G010082F00AtanH6 q11EdgeS004G010082F00AtanH5 q11EdgeS004G010082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b3cb4d07f60cd31c : q11EdgeS004G010082F00AtanH4 = N3.frac (13298177823559228684614815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanH4_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 4 2 = q11EdgeS004G010082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH4 = N3.frac (13298177823559228684614815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3cb4d07f60cd31c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-688022410248572569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-688022410248572569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH5) = N3.frac (-688022410248572569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-688022410248572569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298177823559228684614815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH5)) = N3.frac (13298177823559228684614815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298177823559228684614815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298177823559228684614815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH5)) = q11EdgeS004G010082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F00AtanDown ^ 2) 4 1 q11EdgeS004G010082F00AtanH5 q11EdgeS004G010082F00AtanH4 q11EdgeS004G010082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00b8970f1f6a568b : q11EdgeS004G010082F00AtanH3 = N3.frac (144688598049648882346802144783584068364519941686479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanH3_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 3 3 = q11EdgeS004G010082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH3 = N3.frac (144688598049648882346802144783584068364519941686479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00b8970f1f6a568b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F00AtanH4 = N3.frac (13298177823559228684614815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3cb4d07f60cd31c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-688022410248572569 : Int) * (13298177823559228684614815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9149444358079337521950761135797345340009735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH4) = N3.frac (-9149444358079337521950761135797345340009735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9149444358079337521950761135797345340009735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688598049648882346802144783584068364519941686479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH4)) = N3.frac (144688598049648882346802144783584068364519941686479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688598049648882346802144783584068364519941686479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688598049648882346802144783584068364519941686479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH4)) = q11EdgeS004G010082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F00AtanDown ^ 2) 3 2 q11EdgeS004G010082F00AtanH4 q11EdgeS004G010082F00AtanH3 q11EdgeS004G010082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3199f3f2622d3473 : q11EdgeS004G010082F00AtanH2 = N3.frac (1224424518146430512369524126700444130999460253898755572822791341854397532013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanH2_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 2 4 = q11EdgeS004G010082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH2 = N3.frac (1224424518146430512369524126700444130999460253898755572822791341854397532013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3199f3f2622d3473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F00AtanH3 = N3.frac (144688598049648882346802144783584068364519941686479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00b8970f1f6a568b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-688022410248572569 : Int) * (144688598049648882346802144783584068364519941686479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-99548997965606340208262879680093797217327209673031096351128277594551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH3) = N3.frac (-99548997965606340208262879680093797217327209673031096351128277594551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-99548997965606340208262879680093797217327209673031096351128277594551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424518146430512369524126700444130999460253898755572822791341854397532013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH3)) = N3.frac (1224424518146430512369524126700444130999460253898755572822791341854397532013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424518146430512369524126700444130999460253898755572822791341854397532013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424518146430512369524126700444130999460253898755572822791341854397532013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH3)) = q11EdgeS004G010082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F00AtanDown ^ 2) 2 3 q11EdgeS004G010082F00AtanH3 q11EdgeS004G010082F00AtanH2 q11EdgeS004G010082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_494dcf50efb0b9cf : q11EdgeS004G010082F00AtanH1 = N3.frac (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanH1_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 1 5 = q11EdgeS004G010082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH1 = N3.frac (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_494dcf50efb0b9cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F00AtanH2 = N3.frac (1224424518146430512369524126700444130999460253898755572822791341854397532013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3199f3f2622d3473
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-688022410248572569 : Int) * (1224424518146430512369524126700444130999460253898755572822791341854397532013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-842431508142554202040260150845263808562015243670142078139473340589424284669341229809731151397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH2) = N3.frac (-842431508142554202040260150845263808562015243670142078139473340589424284669341229809731151397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-842431508142554202040260150845263808562015243670142078139473340589424284669341229809731151397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH2)) = N3.frac (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH2)) = q11EdgeS004G010082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F00AtanDown ^ 2) 1 4 q11EdgeS004G010082F00AtanH2 q11EdgeS004G010082F00AtanH1 q11EdgeS004G010082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08e240b785946991 : q11EdgeS004G010082F00AtanH0 = N3.frac (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanH0_exact : hsum (-q11EdgeS004G010082F00AtanDown ^ 2) 0 6 = q11EdgeS004G010082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge8 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (-688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F00AtanH0 = N3.frac (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08e240b785946991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F00AtanH1 = N3.frac (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_494dcf50efb0b9cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-688022410248572569 : Int) * (2467064184057143002612048030365681847102315161306690279146754917561323193852355165935291400680593883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1697395446152923588490750459847600094995973940032655480475776461634728904494795906777914023845494514843701599942995427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH1) = N3.frac (-1697395446152923588490750459847600094995973940032655480475776461634728904494795906777914023845494514843701599942995427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1697395446152923588490750459847600094995973940032655480475776461634728904494795906777914023845494514843701599942995427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH1)) = N3.frac (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F00AtanDown ^ 2)) * q11EdgeS004G010082F00AtanH1)) = q11EdgeS004G010082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F00AtanDown ^ 2) 0 5 q11EdgeS004G010082F00AtanH1 q11EdgeS004G010082F00AtanH0 q11EdgeS004G010082F00AtanH1_exact hBridge33
theorem q11EdgeS004G010082F00AtanP0_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4020f3a73718094 : q11EdgeS004G010082F00AtanP1 = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanP1_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP1 = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4020f3a73718094
  have hBridge2 : q11EdgeS004G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge10 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (688022410248572569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00AtanP0 * (q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (688022410248572569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (688022410248572569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F00AtanP0 * (q11EdgeS004G010082F00AtanDown ^ 2)) = q11EdgeS004G010082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00AtanDown ^ 2) 0 q11EdgeS004G010082F00AtanP0 q11EdgeS004G010082F00AtanP1 q11EdgeS004G010082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8753d03d9ac2a905 : q11EdgeS004G010082F00AtanP2 = N3.frac (473374837004255096028330902059259761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanP2_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP2 = N3.frac (473374837004255096028330902059259761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8753d03d9ac2a905
  have hBridge2 : q11EdgeS004G010082F00AtanP1 = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4020f3a73718094
  have hBridge3 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge10 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (688022410248572569 : Int) * (688022410248572569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (473374837004255096028330902059259761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00AtanP1 * (q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (473374837004255096028330902059259761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (473374837004255096028330902059259761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (473374837004255096028330902059259761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F00AtanP1 * (q11EdgeS004G010082F00AtanDown ^ 2)) = q11EdgeS004G010082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00AtanDown ^ 2) 1 q11EdgeS004G010082F00AtanP1 q11EdgeS004G010082F00AtanP2 q11EdgeS004G010082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a01361ffd7286332 : q11EdgeS004G010082F00AtanP3 = N3.frac (325692496306692770758297608663389772686201599030096009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanP3_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP3 = N3.frac (325692496306692770758297608663389772686201599030096009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a01361ffd7286332
  have hBridge2 : q11EdgeS004G010082F00AtanP2 = N3.frac (473374837004255096028330902059259761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8753d03d9ac2a905
  have hBridge3 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge10 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (473374837004255096028330902059259761 : Int) * (688022410248572569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (325692496306692770758297608663389772686201599030096009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00AtanP2 * (q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (325692496306692770758297608663389772686201599030096009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325692496306692770758297608663389772686201599030096009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (325692496306692770758297608663389772686201599030096009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F00AtanP2 * (q11EdgeS004G010082F00AtanDown ^ 2)) = q11EdgeS004G010082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00AtanDown ^ 2) 2 q11EdgeS004G010082F00AtanP2 q11EdgeS004G010082F00AtanP3 q11EdgeS004G010082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac156a8913273bd5 : q11EdgeS004G010082F00AtanP4 = N3.frac (224083736308805079777679082130940424824928049955475480966380563273777121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanP4_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP4 = N3.frac (224083736308805079777679082130940424824928049955475480966380563273777121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac156a8913273bd5
  have hBridge2 : q11EdgeS004G010082F00AtanP3 = N3.frac (325692496306692770758297608663389772686201599030096009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a01361ffd7286332
  have hBridge3 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge10 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325692496306692770758297608663389772686201599030096009 : Int) * (688022410248572569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (224083736308805079777679082130940424824928049955475480966380563273777121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00AtanP3 * (q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (224083736308805079777679082130940424824928049955475480966380563273777121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224083736308805079777679082130940424824928049955475480966380563273777121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (224083736308805079777679082130940424824928049955475480966380563273777121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F00AtanP3 * (q11EdgeS004G010082F00AtanDown ^ 2)) = q11EdgeS004G010082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00AtanDown ^ 2) 3 q11EdgeS004G010082F00AtanP3 q11EdgeS004G010082F00AtanP4 q11EdgeS004G010082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c8efb2be809dee9 : q11EdgeS004G010082F00AtanP5 = N3.frac (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanP5_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP5 = N3.frac (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c8efb2be809dee9
  have hBridge2 : q11EdgeS004G010082F00AtanP4 = N3.frac (224083736308805079777679082130940424824928049955475480966380563273777121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac156a8913273bd5
  have hBridge3 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge10 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224083736308805079777679082130940424824928049955475480966380563273777121 : Int) * (688022410248572569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00AtanP4 * (q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F00AtanP4 * (q11EdgeS004G010082F00AtanDown ^ 2)) = q11EdgeS004G010082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00AtanDown ^ 2) 4 q11EdgeS004G010082F00AtanP4 q11EdgeS004G010082F00AtanP5 q11EdgeS004G010082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3553817c9ef25162 : q11EdgeS004G010082F00AtanP6 = N3.frac (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanP6_exact : (q11EdgeS004G010082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G010082F00AtanP6 = N3.frac (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3553817c9ef25162
  have hBridge2 : q11EdgeS004G010082F00AtanP5 = N3.frac (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c8efb2be809dee9
  have hBridge3 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-829471163 : Int) * (-829471163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688022410248572569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F00AtanDown ^ 2) = (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanDown) := pow_two q11EdgeS004G010082F00AtanDown
  have hBridge10 : (q11EdgeS004G010082F00AtanDown ^ 2) = N3.frac (688022410248572569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154174632352689645214279282294905204957320680791650373727991160041105443837911439300393849 : Int) * (688022410248572569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F00AtanP5 * (q11EdgeS004G010082F00AtanDown ^ 2)) = N3.frac (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F00AtanP5 * (q11EdgeS004G010082F00AtanDown ^ 2)) = q11EdgeS004G010082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F00AtanDown ^ 2) 5 q11EdgeS004G010082F00AtanP5 q11EdgeS004G010082F00AtanP6 q11EdgeS004G010082F00AtanP5_exact hBridge19
def q11EdgeS004G010082F00AtanSeries : QI := ⟨((-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267 : Rat) / (45045 * 2 ^ 520)), ((-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G010082F00AtanShifted : QI := ⟨((3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G010082F00AtanPositive : QI := ⟨((19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G010082F00AtanValue : QI := ⟨((729290704259 : Rat) / 549755813888), ((182322676065 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a430bf09d5b69896 : q11EdgeS004G010082F00AtanSeries.lo = N3.frac (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8a63c0d9c0b0d68 : q11EdgeS004G010082F00AtanSeries.hi = N3.frac (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanSeries_exact : atser q11EdgeS004G010082F00AtanRatio = q11EdgeS004G010082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082F00AtanRatio q11EdgeS004G010082F00AtanDown q11EdgeS004G010082F00AtanUp q11EdgeS004G010082F00AtanH0 q11EdgeS004G010082F00AtanP6 q11EdgeS004G010082F00AtanSeries
    q11EdgeS004G010082F00AtanDown_exact q11EdgeS004G010082F00AtanUp_exact q11EdgeS004G010082F00AtanH0_exact q11EdgeS004G010082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F00AtanDown = N3.frac (-829471163) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F00AtanUp = N3.frac (-414735581) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082F00AtanH0 = N3.frac (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08e240b785946991
  have hBridge7 : q11EdgeS004G010082F00AtanP6 = N3.frac (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3553817c9ef25162
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-829471163 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829471162 rfl
  have hBridge11 : q11EdgeS004G010082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-829471163 : Int) * (8947494130175692110234171440239976296952335576179319439302754194636882375559450244595814371201653740430889647183970121552413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-7421688362092504729005862386877238138125487145939735191866963430928583186749499970025524611412749435598510156774347371681331376566319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanH0) = N3.frac (-7421688362092504729005862386877238138125487145939735191866963430928583186749499970025524611412749435598510156774347371681331376566319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082F00AtanDown) = N3.frac (829471163) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-829471163) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (829471163 : Int) * (106075602150485084120911977388222966519800524348824734990942649537553936394187203608700555999542551757728081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) = N3.frac (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) / (13 : Rat)) = N3.frac (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-7421688362092504729005862386877238138125487145939735191866963430928583186749499970025524611412749435598510156774347371681331376566319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanH0) - (((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) / (13 : Rat))) = N3.frac (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-7421688362092504729005862386877238138125487145939735191866963430928583186749499970025524611412749435598510156774347371681331376566319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (87986653081688163739925690504839006542489003459629470616103993978216275796114486217026647103687187874470405584828203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-116639518918871468340523722965736227165071291502887345801473731016371570490282191954559189112839554762617239354902212237149099699227613679256134146440407796477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanH0) + (((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) / (13 : Rat))) = N3.frac (-116639518918871468340523722965736227165071291502887345801473731016371570490282191954559189112839554762617239354902212237149099699227613679256134146440407796477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-414735581 : Int) * 1099511627776 - (-829471163 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G010082F00AtanUp - q11EdgeS004G010082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-116639518918871468340523722965736227165071291502887345801473731016371570490282191954559189112839554762617239354902212237149099699227613679256134146440407796477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanH0) + (((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F00AtanUp - q11EdgeS004G010082F00AtanDown)) = N3.frac (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082F00AtanSeries.lo = N3.frac (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a430bf09d5b69896
  have hBridge53 : q11EdgeS004G010082F00AtanSeries.hi = N3.frac (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8a63c0d9c0b0d68
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanH0) - (((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) / (13 : Rat))) = q11EdgeS004G010082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082F00AtanDown * q11EdgeS004G010082F00AtanH0) + (((-q11EdgeS004G010082F00AtanDown) * q11EdgeS004G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F00AtanUp - q11EdgeS004G010082F00AtanDown)) = q11EdgeS004G010082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4174ee0e5cba078d : q11EdgeS004G010082F00AtanShifted.lo = N3.frac (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c610961e4cb06cce : q11EdgeS004G010082F00AtanShifted.hi = N3.frac (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanShifted_exact : atanS q11EdgeS004G010082F00AtanReduced = q11EdgeS004G010082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082F00AtanReduced q11EdgeS004G010082F00AtanRatio q11EdgeS004G010082F00AtanIndex q11EdgeS004G010082F00AtanSeries q11EdgeS004G010082F00AtanShifted
    q11EdgeS004G010082F00AtanIndex_exact q11EdgeS004G010082F00AtanRatio_exact q11EdgeS004G010082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082F00AtanSeries.lo = N3.frac (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a430bf09d5b69896
  have hBridge9 : q11EdgeS004G010082F00AtanSeries.hi = N3.frac (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8a63c0d9c0b0d68
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-116639518918871468340523722965736227165681039008743444776191416051570104805621640748534421344209155440886278146169285626633094363656165891226214057143267243267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082F00AtanSeries.lo) = N3.frac (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-116639518778252304891539852903152179949038115260441742465130105525920845243957321979422846754520366350122243514007808124785338370902159614782593334818566818557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082F00AtanSeries.hi) = N3.frac (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082F00AtanShifted.lo = N3.frac (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4174ee0e5cba078d
  have hBridge21 : q11EdgeS004G010082F00AtanShifted.hi = N3.frac (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c610961e4cb06cce
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082F00AtanSeries.lo) = q11EdgeS004G010082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082F00AtanSeries.hi) = q11EdgeS004G010082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_95aed1b599673d13 : q11EdgeS004G010082F00AtanPositive.lo = N3.frac (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_567e71890e59e9d5 : q11EdgeS004G010082F00AtanPositive.hi = N3.frac (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F00AtanPositive_exact : atanP q11EdgeS004G010082F00AtanMagnitude = q11EdgeS004G010082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082F00AtanMagnitude q11EdgeS004G010082F00AtanReduced q11EdgeS004G010082F00AtanShifted q11EdgeS004G010082F00AtanPositive
    q11EdgeS004G010082F00AtanReduced_exact q11EdgeS004G010082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F00AtanMagnitude = N3.frac (76621336208650527743) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (1 : Int) * 19093929831250000000 < (76621336208650527743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57527406377400527742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082F00AtanShifted.lo = N3.frac (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4174ee0e5cba078d
  have hBridge24 : q11EdgeS004G010082F00AtanShifted.hi = N3.frac (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c610961e4cb06cce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3601083835078819602502562553271574215139427715156523577685362526915323342761425742440970566293862490481897985884462950634329834352327446744502149554264703451314939385272379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F00AtanShifted.hi) = N3.frac (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3601083835065409114015489734452226131469002047847437439934454340611173290526028601433726039689607176040348233301363900309813531448257235188379772094569656392709039850629847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F00AtanShifted.lo) = N3.frac (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082F00AtanPositive.lo = N3.frac (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95aed1b599673d13
  have hBridge46 : q11EdgeS004G010082F00AtanPositive.hi = N3.frac (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567e71890e59e9d5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F00AtanShifted.hi) = q11EdgeS004G010082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F00AtanShifted.lo) = q11EdgeS004G010082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082F00AtanValue_exact : atanI q11EdgeS004G010082F00AtanArgument = q11EdgeS004G010082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082F00AtanArgument q11EdgeS004G010082F00AtanMagnitude q11EdgeS004G010082F00AtanPositive q11EdgeS004G010082F00AtanValue
    q11EdgeS004G010082F00AtanMagnitude_exact q11EdgeS004G010082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F00AtanArgument = N3.frac (76621336208650527743) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (0 : Int) * 19093929831250000000 ≤ (76621336208650527743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76621336208650527743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F00AtanPositive.lo = N3.frac (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95aed1b599673d13
  have hBridge10 : q11EdgeS004G010082F00AtanPositive.hi = N3.frac (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567e71890e59e9d5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1458581408518 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6721458305714387850546553318887505863876457086322532789139779587633916853513532180630216092277328617569548747434125402471580576222530324984301293956580572872957197164899991552 rfl
  have hInt13 : (19560289143381677327470406074593824241790005098775402980202419799757293811423275910167635381406024861004778840113390143775899381107404648662601622424350240692169980346873632877 : Int) * 1099511627776 < ((1458581408518 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8023529687553783202927859670472414517283407010078452555087706379955117832391324351841474038604706658316620321218468937389438555888410428024417058569763619127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G010082F00AtanPositive.lo) = N3.frac (1458581408518) 1099511627776 := root129_rdn_cert (1458581408518 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1458581408520 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6721458419200388100657590714623838488026943156533773668076120872751234109620794831808692958730857294636582671857467276309055216306357329131872257199485274013317128443444330495 rfl
  have hInt17 : (19560289143395087816031203833379513180727802831031288719859127306543448790379810481012825081439804458108687043350899370479846529354737831918029095544599991515819471644147885971 : Int) * 1099511627776 ≤ (1458581408520 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8023529574067782952816822274736081893132920939867211676151365094837800576284061700662997172151177981249586396795127063551963915804583423876846095326858917986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G010082F00AtanPositive.hi) = N3.frac (1458581408520) 1099511627776 := root129_rup_cert (1458581408520 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082F00AtanValue.lo = N3.frac (729290704259) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082F00AtanValue.hi = N3.frac (182322676065) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458581408518 : Int) * 549755813888 = (729290704259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082F00AtanPositive.lo) = q11EdgeS004G010082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1458581408520 : Int) * 137438953472 = (182322676065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082F00AtanPositive.hi) = q11EdgeS004G010082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082F00 : EV := ⟨⟨((251090076123 : Rat) / 274877906944), ((1004360304497 : Rat) / 1099511627776)⟩, ⟨((2224771554783 : Rat) / 2199023255552), ((2224771554785 : Rat) / 2199023255552)⟩, ⟨((729290704259 : Rat) / 549755813888), ((182322676065 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G010082F00AtU_exact : edge q11EdgeS004G010082F00U q11EdgeS004G010082Y = q11EdgeS004G010082F00 := by
  refine q11Edge082_exact q11EdgeS004G010082F00U q11EdgeS004G010082Y q11EdgeS004G010082F00LogArgument q11EdgeS004G010082F00AtanArgument q11EdgeS004G010082F00LogValue q11EdgeS004G010082F00AtanValue q11EdgeS004G010082F00
    q11EdgeS004G010082F00LogArgument_exact q11EdgeS004G010082F00AtanArgument_exact q11EdgeS004G010082F00LogValue_exact q11EdgeS004G010082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F00U = N3.frac (229864008625951583229) (86133886866642605000) := rfl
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
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (229864008625951583229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229864008625951583229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082F00LogValue.lo = N3.frac (2224771554783) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G010082F00LogValue.hi = N3.frac (2224771554785) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2224771554783 : Int) * (2199023255552 : Int) = (2224771554783 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) = N3.frac (2224771554783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2224771554785 : Int) * (2199023255552 : Int) = (2224771554785 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) = N3.frac (2224771554785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082F00AtanValue.lo = N3.frac (729290704259) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082F00AtanValue.hi = N3.frac (182322676065) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2224771554783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (25748299231 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) - (1 : Rat)) = N3.frac (25748299231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229864008625951583229 : Int) * (25748299231 : Int) * (189410420310832077719165992960000 : Int) = (5918607276538166517098493196899 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) - (1 : Rat))) = N3.frac (5918607276538166517098493196899) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (729290704259 : Int) * (591907563471350242872393728 : Int) = (522188457513909057236015625 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.lo) = N3.frac (522188457513909057236015625) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5918607276538166517098493196899 : Int) * 591907563471350242872393728 + (522188457513909057236015625 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (173018913680989064832623493196899 : Int) * 189410420310832077719165992960000 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.lo)) = N3.frac (173018913680989064832623493196899) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2224771554785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (25748299233 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) - (1 : Rat)) = N3.frac (25748299233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (229864008625951583229 : Int) * (25748299233 : Int) * (189410420310832077719165992960000 : Int) = (5918607276997894534350396363357 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) - (1 : Rat))) = N3.frac (5918607276997894534350396363357) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (147976890867837560718098432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (182322676065 : Int) * (147976890867837560718098432 : Int) = (130547114378656269901171875 : Int) * 17226777373328521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.hi) = N3.frac (130547114378656269901171875) (147976890867837560718098432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (147976890867837560718098432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5918607276997894534350396363357 : Int) * 147976890867837560718098432 + (130547114378656269901171875 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (173018913681677920007850396363357 : Int) * 189410420310832077719165992960000 * 147976890867837560718098432 := rfl
  have hBridge77 : ((q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.hi)) = N3.frac (173018913681677920007850396363357) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1004360304492 : Int) * 189410420310832077719165992960000 ≤ (173018913680989064832623493196899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74515795871288439864553189146624 rfl
  have hInt80 : (173018913680989064832623493196899 : Int) * 1099511627776 < ((1004360304492 : Int)+1) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114894624439543637854612803813375 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.lo))) = N3.frac (1004360304492) 1099511627776 := root129_rdn_cert (1004360304492 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1004360304497 : Int)-1) * 189410420310832077719165992960000 < (173018913681677920007850396363357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74278389643614139687653481644031 rfl
  have hInt84 : (173018913681677920007850396363357 : Int) * 1099511627776 ≤ (1004360304497 : Int) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115132030667217938031512511315968 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.hi))) = N3.frac (1004360304497) 1099511627776 := root129_rup_cert (1004360304497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082F00.g.lo = N3.frac (251090076123) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1004360304492 : Int) * 274877906944 = (251090076123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.lo))) = q11EdgeS004G010082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082F00.g.hi = N3.frac (1004360304497) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1004360304497 : Int) * 1099511627776 = (1004360304497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F00AtanValue.hi))) = q11EdgeS004G010082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082F00.l.lo = N3.frac (2224771554783) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2224771554783 : Int) * 2199023255552 = (2224771554783 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.lo) = q11EdgeS004G010082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082F00.l.hi = N3.frac (2224771554785) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2224771554785 : Int) * 2199023255552 = (2224771554785 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F00LogValue.hi) = q11EdgeS004G010082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082F00.a.lo = N3.frac (729290704259) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (729290704259 : Int) * 549755813888 = (729290704259 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082F00AtanValue.lo = q11EdgeS004G010082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082F00.a.hi = N3.frac (182322676065) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (182322676065 : Int) * 137438953472 = (182322676065 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G010082F00AtanValue.hi = q11EdgeS004G010082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082F00_exact : edge (q11EdgeS004G010082X + frequencyEdge 0) q11EdgeS004G010082Y = q11EdgeS004G010082F00 := by
  rw [q11EdgeS004G010082F00U_exact]
  exact q11EdgeS004G010082F00AtU_exact

end Li2Lean.P0.Q11Data
end
