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
def q11EdgeS004G010082F03U : Rat := ((488265669225879398229 : Rat) / 86133886866642605000)
def q11EdgeS004G010082F03LogArgument : Rat := ((241684567152202159911510765446295168336441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082F03AtanArgument : Rat := ((162755223075293132743 : Rat) / 19093929831250000000)
theorem q11EdgeS004G010082F03U_exact : q11EdgeS004G010082X + frequencyEdge 3 = q11EdgeS004G010082F03U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 2 + (7 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (488265669225879398229 : Int) * 86133886866642605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G010082X + frequencyEdge 3) = N3.frac (488265669225879398229) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082F03U = N3.frac (488265669225879398229) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (488265669225879398229 : Int) * 86133886866642605000 = (488265669225879398229 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X + frequencyEdge 3) = q11EdgeS004G010082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082F03LogArgument_exact : q11EdgeS004G010082F03U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082F03LogArgument := by
  have hBridge1 : q11EdgeS004G010082F03U = N3.frac (488265669225879398229) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (488265669225879398229 : Int) * (488265669225879398229 : Int) * (7419046466755587434695464801186025000000 : Int) = (238403363744595872030221702946295168336441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082F03U * q11EdgeS004G010082F03U) = N3.frac (238403363744595872030221702946295168336441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03U ^ 2) = (q11EdgeS004G010082F03U * q11EdgeS004G010082F03U) := pow_two q11EdgeS004G010082F03U
  have hBridge8 : (q11EdgeS004G010082F03U ^ 2) = N3.frac (238403363744595872030221702946295168336441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((238403363744595872030221702946295168336441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (241684567152202159911510765446295168336441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082F03U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (241684567152202159911510765446295168336441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082F03LogArgument = N3.frac (241684567152202159911510765446295168336441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241684567152202159911510765446295168336441 : Int) * 7419046466755587434695464801186025000000 = (241684567152202159911510765446295168336441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082F03U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082F03AtanArgument_exact : q11EdgeS004G010082F03U / q11EdgeS004G010082Y = q11EdgeS004G010082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G010082F03U = N3.frac (488265669225879398229) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (488265669225879398229 : Int) * 17226777373328521 * (19093929831250000000 : Int) = (162755223075293132743 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082F03U / q11EdgeS004G010082Y) = N3.frac (162755223075293132743) (19093929831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082F03AtanArgument = N3.frac (162755223075293132743) (19093929831250000000) := rfl
  have hInt10 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (162755223075293132743 : Int) * 19093929831250000000 = (162755223075293132743 : Int) * 19093929831250000000 := rfl
  have hBridge13 : (q11EdgeS004G010082F03U / q11EdgeS004G010082Y) = q11EdgeS004G010082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082F03LogK : Int := 5
def q11EdgeS004G010082F03LogDown : Rat := ((279827688509 : Rat) / 274877906944)
def q11EdgeS004G010082F03LogUp : Rat := ((1119310754037 : Rat) / 1099511627776)
def q11EdgeS004G010082F03LogY : Rat := ((4949781565 : Rat) / 554705595453)
theorem q11EdgeS004G010082F03LogK_exact : logRed q11EdgeS004G010082F03LogArgument = q11EdgeS004G010082F03LogK := by
  have hBridge1 : q11EdgeS004G010082F03LogArgument = N3.frac (241684567152202159911510765446295168336441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3394760733770017762164293932599130113161 : Int) * 241684567152202159911510765446295168336441 + (-110588507863234031068594198324202670752498 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082F03LogArgument.num = (241684567152202159911510765446295168336441 : Int) ∧ q11EdgeS004G010082F03LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (3394760733770017762164293932599130113161) (-110588507863234031068594198324202670752498) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 241684567152202159911510765446295168336441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (241684567152202159911510765446295168336441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 241684567152202159911510765446295168336441 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (241684567152202159911510765446295168336441 : Int) * 1 * (237409486936178797910254873637952800000000 : Int) = (241684567152202159911510765446295168336441 : Int) * 7419046466755587434695464801186025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082F03LogArgument / pow2z (5 : Int)) = N3.frac (241684567152202159911510765446295168336441) (237409486936178797910254873637952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (237409486936178797910254873637952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237409486936178797910254873637952799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (241684567152202159911510765446295168336441 : Int) * 3 ≤ (4 : Int) * 237409486936178797910254873637952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224584246288108711906487198212925694990677 rfl
  have hBridge42 : (q11EdgeS004G010082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (237409486936178797910254873637952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237409486936178797910254873637952799999999 rfl
  have hInt45 : (2 : Int) * 237409486936178797910254873637952800000000 ≤ (241684567152202159911510765446295168336441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250234727584248883914022549062979905009323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G010082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 241684567152202159911510765446295168336441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G010082F03LogDown_exact : rdn (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK) = q11EdgeS004G010082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogArgument = N3.frac (241684567152202159911510765446295168336441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237409486936178797910254873637952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241684567152202159911510765446295168336441 : Int) * 1 * (237409486936178797910254873637952800000000 : Int) = (241684567152202159911510765446295168336441 : Int) * 7419046466755587434695464801186025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK) = N3.frac (241684567152202159911510765446295168336441) (237409486936178797910254873637952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (237409486936178797910254873637952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1119310754036 : Int) * 237409486936178797910254873637952800000000 ≤ (241684567152202159911510765446295168336441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21595889884810166562888610786677128585216 rfl
  have hInt18 : (241684567152202159911510765446295168336441 : Int) * 1099511627776 < ((1119310754036 : Int)+1) * 237409486936178797910254873637952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215813597051368631347366262851275671414783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK)) = N3.frac (1119310754036) 1099511627776 := root129_rdn_cert (1119310754036 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F03LogDown = N3.frac (279827688509) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1119310754036 : Int) * 274877906944 = (279827688509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK)) = q11EdgeS004G010082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F03LogUp_exact : rup (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK) = q11EdgeS004G010082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogArgument = N3.frac (241684567152202159911510765446295168336441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237409486936178797910254873637952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241684567152202159911510765446295168336441 : Int) * 1 * (237409486936178797910254873637952800000000 : Int) = (241684567152202159911510765446295168336441 : Int) * 7419046466755587434695464801186025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK) = N3.frac (241684567152202159911510765446295168336441) (237409486936178797910254873637952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (237409486936178797910254873637952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1119310754037 : Int)-1) * 237409486936178797910254873637952800000000 < (241684567152202159911510765446295168336441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21595889884810166562888610786677128585215 rfl
  have hInt18 : (241684567152202159911510765446295168336441 : Int) * 1099511627776 ≤ (1119310754037 : Int) * 237409486936178797910254873637952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215813597051368631347366262851275671414784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK)) = N3.frac (1119310754037) 1099511627776 := root129_rup_cert (1119310754037 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F03LogUp = N3.frac (1119310754037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1119310754037 : Int) * 1099511627776 = (1119310754037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082F03LogArgument / pow2z q11EdgeS004G010082F03LogK)) = q11EdgeS004G010082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F03LogY_exact : logCoordinate q11EdgeS004G010082F03LogDown = q11EdgeS004G010082F03LogY := by
  have hBridge1 : q11EdgeS004G010082F03LogDown = N3.frac (279827688509) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((279827688509 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (4949781565 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082F03LogDown - (1 : Rat)) = N3.frac (4949781565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((279827688509 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (554705595453 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082F03LogDown + (1 : Rat)) = N3.frac (554705595453) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4949781565 : Int) * 274877906944 * (554705595453 : Int) = (4949781565 : Int) * 274877906944 * (554705595453 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082F03LogDown - (1 : Rat)) / (q11EdgeS004G010082F03LogDown + (1 : Rat))) = N3.frac (4949781565) (554705595453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082F03LogDown = ((q11EdgeS004G010082F03LogDown - (1 : Rat)) / (q11EdgeS004G010082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082F03LogDown = N3.frac (4949781565) (554705595453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt23 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4949781565 : Int) * 554705595453 = (4949781565 : Int) * 554705595453 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082F03LogDown = q11EdgeS004G010082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082F03LogH0 : Rat := ((70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516 : Rat) / 70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591)
def q11EdgeS004G010082F03LogH1 : Rat := ((76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653 : Rat) / 230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199)
def q11EdgeS004G010082F03LogH2 : Rat := ((747772435459365864423816436917591194094355037435430755160942513368872736 : Rat) / 3738649529645369887700533409208367149676491160142532521257872897245805555)
def q11EdgeS004G010082F03LogH3 : Rat := ((347175056019899984172296754536377588592074728397 : Rat) / 2430074887303453317617995994665065276485554504479)
def q11EdgeS004G010082F03LogH4 : Rat := ((125366732479015228210012 : Rat) / 1128227091298513412342433)
def q11EdgeS004G010082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F03LogP1 : Rat := ((24500337541213849225 : Rat) / 307698297626867294275209)
def q11EdgeS004G010082F03LogP2 : Rat := ((600266539633412683071808242941033100625 : Rat) / 94678242362472207179921921870067478304631993681)
def q11EdgeS004G010082F03LogP3 : Rat := ((14706732835715031671303795779661518336667869712393003265625 : Rat) / 29132333997236648475588572019805458309167463585526227438373035562954329)
def q11EdgeS004G010082F03LogP4 : Rat := ((360319918603471399453648071999997233443962571621658883874923998971901375390625 : Rat) / 8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761)
def q11EdgeS004G010082F03LogP5 : Rat := ((8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625 : Rat) / 2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049)
def q11EdgeS004G010082F03LogP6 : Rat := ((216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625 : Rat) / 848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241)
theorem q11EdgeS004G010082F03LogH6_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 6 0 = q11EdgeS004G010082F03LogH6 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082F03LogH5_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 5 1 = q11EdgeS004G010082F03LogH5 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500337541213849225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 307698297626867294275209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH6)) = q11EdgeS004G010082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 5 0 q11EdgeS004G010082F03LogH6 q11EdgeS004G010082F03LogH5 q11EdgeS004G010082F03LogH6_exact hBridge32
theorem q11EdgeS004G010082F03LogH4_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 4 2 = q11EdgeS004G010082F03LogH4 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH4 = N3.frac (125366732479015228210012) (1128227091298513412342433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3384681273895540237027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500337541213849225 : Int) * (1 : Int) * (3384681273895540237027299 : Int) = (24500337541213849225 : Int) * 307698297626867294275209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH5) = N3.frac (24500337541213849225) (3384681273895540237027299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3384681273895540237027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1128227091298513412342433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3384681273895540237027299 + (24500337541213849225 : Int) * 9) * (1128227091298513412342433 : Int) = (125366732479015228210012 : Int) * 9 * 3384681273895540237027299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH5)) = N3.frac (125366732479015228210012) (1128227091298513412342433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1128227091298513412342433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1128227091298513412342433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125366732479015228210012 : Int) * 1128227091298513412342433 = (125366732479015228210012 : Int) * 1128227091298513412342433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH5)) = q11EdgeS004G010082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 4 1 q11EdgeS004G010082F03LogH5 q11EdgeS004G010082F03LogH4 q11EdgeS004G010082F03LogH5_exact hBridge32
theorem q11EdgeS004G010082F03LogH3_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 3 3 = q11EdgeS004G010082F03LogH3 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH3 = N3.frac (347175056019899984172296754536377588592074728397) (2430074887303453317617995994665065276485554504479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F03LogH4 = N3.frac (125366732479015228210012) (1128227091298513412342433) := rfl
  have hInt19 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1128227091298513412342433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347153555329064759659713713523580753783650643497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500337541213849225 : Int) * (125366732479015228210012 : Int) * (347153555329064759659713713523580753783650643497 : Int) = (3071527262174930369005858970976401203440700 : Int) * 307698297626867294275209 * 1128227091298513412342433 := rfl
  have hBridge23 : ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH4) = N3.frac (3071527262174930369005858970976401203440700) (347153555329064759659713713523580753783650643497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347153555329064759659713713523580753783650643497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2430074887303453317617995994665065276485554504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347153555329064759659713713523580753783650643497 + (3071527262174930369005858970976401203440700 : Int) * 7) * (2430074887303453317617995994665065276485554504479 : Int) = (347175056019899984172296754536377588592074728397 : Int) * 7 * 347153555329064759659713713523580753783650643497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH4)) = N3.frac (347175056019899984172296754536377588592074728397) (2430074887303453317617995994665065276485554504479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2430074887303453317617995994665065276485554504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2430074887303453317617995994665065276485554504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347175056019899984172296754536377588592074728397 : Int) * 2430074887303453317617995994665065276485554504479 = (347175056019899984172296754536377588592074728397 : Int) * 2430074887303453317617995994665065276485554504479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH4)) = q11EdgeS004G010082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 3 2 q11EdgeS004G010082F03LogH4 q11EdgeS004G010082F03LogH3 q11EdgeS004G010082F03LogH4_exact hBridge32
theorem q11EdgeS004G010082F03LogH2_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 2 4 = q11EdgeS004G010082F03LogH2 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH2 = N3.frac (747772435459365864423816436917591194094355037435430755160942513368872736) (3738649529645369887700533409208367149676491160142532521257872897245805555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F03LogH3 = N3.frac (347175056019899984172296754536377588592074728397) (2430074887303453317617995994665065276485554504479) := rfl
  have hInt19 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2430074887303453317617995994665065276485554504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (747729905929073977540106681841673429935298232028506504251574579449161111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500337541213849225 : Int) * (347175056019899984172296754536377588592074728397 : Int) * (747729905929073977540106681841673429935298232028506504251574579449161111 : Int) = (8505906058377376741951015183552831811361081384850181873586783942325 : Int) * 307698297626867294275209 * 2430074887303453317617995994665065276485554504479 := rfl
  have hBridge23 : ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH3) = N3.frac (8505906058377376741951015183552831811361081384850181873586783942325) (747729905929073977540106681841673429935298232028506504251574579449161111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (747729905929073977540106681841673429935298232028506504251574579449161111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3738649529645369887700533409208367149676491160142532521257872897245805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 747729905929073977540106681841673429935298232028506504251574579449161111 + (8505906058377376741951015183552831811361081384850181873586783942325 : Int) * 5) * (3738649529645369887700533409208367149676491160142532521257872897245805555 : Int) = (747772435459365864423816436917591194094355037435430755160942513368872736 : Int) * 5 * 747729905929073977540106681841673429935298232028506504251574579449161111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH3)) = N3.frac (747772435459365864423816436917591194094355037435430755160942513368872736) (3738649529645369887700533409208367149676491160142532521257872897245805555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3738649529645369887700533409208367149676491160142532521257872897245805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3738649529645369887700533409208367149676491160142532521257872897245805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (747772435459365864423816436917591194094355037435430755160942513368872736 : Int) * 3738649529645369887700533409208367149676491160142532521257872897245805555 = (747772435459365864423816436917591194094355037435430755160942513368872736 : Int) * 3738649529645369887700533409208367149676491160142532521257872897245805555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH3)) = q11EdgeS004G010082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 2 3 q11EdgeS004G010082F03LogH3 q11EdgeS004G010082F03LogH2 q11EdgeS004G010082F03LogH3_exact hBridge32
theorem q11EdgeS004G010082F03LogH1_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 1 5 = q11EdgeS004G010082F03LogH1 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH1 = N3.frac (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653) (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F03LogH2 = N3.frac (747772435459365864423816436917591194094355037435430755160942513368872736) (3738649529645369887700533409208367149676491160142532521257872897245805555) := rfl
  have hInt19 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3738649529645369887700533409208367149676491160142532521257872897245805555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500337541213849225 : Int) * (747772435459365864423816436917591194094355037435430755160942513368872736 : Int) * (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) = (3664135414554002324799218818600681214507606497117129379161206442353323876285133549943445920 : Int) * 307698297626867294275209 * 3738649529645369887700533409208367149676491160142532521257872897245805555 := rfl
  have hBridge23 : ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH2) = N3.frac (3664135414554002324799218818600681214507606497117129379161206442353323876285133549943445920) (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 + (3664135414554002324799218818600681214507606497117129379161206442353323876285133549943445920 : Int) * 3) * (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) = (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653 : Int) * 3 * 230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH2)) = N3.frac (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653) (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653 : Int) * 230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 = (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653 : Int) * 230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH2)) = q11EdgeS004G010082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 1 4 q11EdgeS004G010082F03LogH2 q11EdgeS004G010082F03LogH1 q11EdgeS004G010082F03LogH2_exact hBridge32
theorem q11EdgeS004G010082F03LogH0_exact : hsum (q11EdgeS004G010082F03LogY ^ 2) 0 6 = q11EdgeS004G010082F03LogH0 := by
  have hBridge1 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt2 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge6 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge8 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F03LogH0 = N3.frac (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516) (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F03LogH1 = N3.frac (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653) (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199) := rfl
  have hInt19 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24500337541213849225 : Int) * (76695403848439116887165544254892504155709196086659252991175911868080810097337349019625881511653 : Int) * (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) = (1879063282146470022397559767595844456571232490832915676243228849367689611841143499803647297226571329416481822518925 : Int) * 307698297626867294275209 * 230075219139073688654522235108221710423484065440486407585390251984915370320383191658227814197199 := rfl
  have hBridge23 : ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH1) = N3.frac (1879063282146470022397559767595844456571232490832915676243228849367689611841143499803647297226571329416481822518925) (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 + (1879063282146470022397559767595844456571232490832915676243228849367689611841143499803647297226571329416481822518925 : Int) * 1) * (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) = (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516 : Int) * 1 * 70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH1)) = N3.frac (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516) (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516 : Int) * 70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 = (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516 : Int) * 70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F03LogY ^ 2) * q11EdgeS004G010082F03LogH1)) = q11EdgeS004G010082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 0 5 q11EdgeS004G010082F03LogH1 q11EdgeS004G010082F03LogH0 q11EdgeS004G010082F03LogH1_exact hBridge32
theorem q11EdgeS004G010082F03LogP0_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F03LogP0 := by
  have hBridge1 : q11EdgeS004G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082F03LogP1_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F03LogP1 := by
  have hBridge1 : q11EdgeS004G010082F03LogP1 = N3.frac (24500337541213849225) (307698297626867294275209) := rfl
  have hBridge2 : q11EdgeS004G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt4 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge8 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge10 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24500337541213849225 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 1 * 307698297626867294275209 := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogP0 * (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24500337541213849225 : Int) * 307698297626867294275209 = (24500337541213849225 : Int) * 307698297626867294275209 := rfl
  have hBridge19 : (q11EdgeS004G010082F03LogP0 * (q11EdgeS004G010082F03LogY ^ 2)) = q11EdgeS004G010082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 0 q11EdgeS004G010082F03LogP0 q11EdgeS004G010082F03LogP1 q11EdgeS004G010082F03LogP0_exact hBridge19
theorem q11EdgeS004G010082F03LogP2_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F03LogP2 := by
  have hBridge1 : q11EdgeS004G010082F03LogP2 = N3.frac (600266539633412683071808242941033100625) (94678242362472207179921921870067478304631993681) := rfl
  have hBridge2 : q11EdgeS004G010082F03LogP1 = N3.frac (24500337541213849225) (307698297626867294275209) := rfl
  have hBridge3 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt4 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge8 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge10 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge9.trans hBridge8
  have hInt11 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94678242362472207179921921870067478304631993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24500337541213849225 : Int) * (24500337541213849225 : Int) * (94678242362472207179921921870067478304631993681 : Int) = (600266539633412683071808242941033100625 : Int) * 307698297626867294275209 * 307698297626867294275209 := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogP1 * (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (600266539633412683071808242941033100625) (94678242362472207179921921870067478304631993681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94678242362472207179921921870067478304631993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94678242362472207179921921870067478304631993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (600266539633412683071808242941033100625 : Int) * 94678242362472207179921921870067478304631993681 = (600266539633412683071808242941033100625 : Int) * 94678242362472207179921921870067478304631993681 := rfl
  have hBridge19 : (q11EdgeS004G010082F03LogP1 * (q11EdgeS004G010082F03LogY ^ 2)) = q11EdgeS004G010082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 1 q11EdgeS004G010082F03LogP1 q11EdgeS004G010082F03LogP2 q11EdgeS004G010082F03LogP1_exact hBridge19
theorem q11EdgeS004G010082F03LogP3_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F03LogP3 := by
  have hBridge1 : q11EdgeS004G010082F03LogP3 = N3.frac (14706732835715031671303795779661518336667869712393003265625) (29132333997236648475588572019805458309167463585526227438373035562954329) := rfl
  have hBridge2 : q11EdgeS004G010082F03LogP2 = N3.frac (600266539633412683071808242941033100625) (94678242362472207179921921870067478304631993681) := rfl
  have hBridge3 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt4 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge8 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge10 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge9.trans hBridge8
  have hInt11 : (94678242362472207179921921870067478304631993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29132333997236648475588572019805458309167463585526227438373035562954329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600266539633412683071808242941033100625 : Int) * (24500337541213849225 : Int) * (29132333997236648475588572019805458309167463585526227438373035562954329 : Int) = (14706732835715031671303795779661518336667869712393003265625 : Int) * 94678242362472207179921921870067478304631993681 * 307698297626867294275209 := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogP2 * (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (14706732835715031671303795779661518336667869712393003265625) (29132333997236648475588572019805458309167463585526227438373035562954329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29132333997236648475588572019805458309167463585526227438373035562954329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29132333997236648475588572019805458309167463585526227438373035562954329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14706732835715031671303795779661518336667869712393003265625 : Int) * 29132333997236648475588572019805458309167463585526227438373035562954329 = (14706732835715031671303795779661518336667869712393003265625 : Int) * 29132333997236648475588572019805458309167463585526227438373035562954329 := rfl
  have hBridge19 : (q11EdgeS004G010082F03LogP2 * (q11EdgeS004G010082F03LogY ^ 2)) = q11EdgeS004G010082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 2 q11EdgeS004G010082F03LogP2 q11EdgeS004G010082F03LogP3 q11EdgeS004G010082F03LogP2_exact hBridge19
theorem q11EdgeS004G010082F03LogP4_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F03LogP4 := by
  have hBridge1 : q11EdgeS004G010082F03LogP4 = N3.frac (360319918603471399453648071999997233443962571621658883874923998971901375390625) (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761) := rfl
  have hBridge2 : q11EdgeS004G010082F03LogP3 = N3.frac (14706732835715031671303795779661518336667869712393003265625) (29132333997236648475588572019805458309167463585526227438373035562954329) := rfl
  have hBridge3 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt4 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge8 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge10 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge9.trans hBridge8
  have hInt11 : (29132333997236648475588572019805458309167463585526227438373035562954329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14706732835715031671303795779661518336667869712393003265625 : Int) * (24500337541213849225 : Int) * (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 : Int) = (360319918603471399453648071999997233443962571621658883874923998971901375390625 : Int) * 29132333997236648475588572019805458309167463585526227438373035562954329 * 307698297626867294275209 := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogP3 * (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (360319918603471399453648071999997233443962571621658883874923998971901375390625) (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360319918603471399453648071999997233443962571621658883874923998971901375390625 : Int) * 8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 = (360319918603471399453648071999997233443962571621658883874923998971901375390625 : Int) * 8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 := rfl
  have hBridge19 : (q11EdgeS004G010082F03LogP3 * (q11EdgeS004G010082F03LogY ^ 2)) = q11EdgeS004G010082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 3 q11EdgeS004G010082F03LogP3 q11EdgeS004G010082F03LogP4 q11EdgeS004G010082F03LogP3_exact hBridge19
theorem q11EdgeS004G010082F03LogP5_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F03LogP5 := by
  have hBridge1 : q11EdgeS004G010082F03LogP5 = N3.frac (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625) (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049) := rfl
  have hBridge2 : q11EdgeS004G010082F03LogP4 = N3.frac (360319918603471399453648071999997233443962571621658883874923998971901375390625) (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761) := rfl
  have hBridge3 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt4 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge8 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge10 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge9.trans hBridge8
  have hInt11 : (8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360319918603471399453648071999997233443962571621658883874923998971901375390625 : Int) * (24500337541213849225 : Int) * (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 : Int) = (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625 : Int) * 8963969576847026830695671497722923782733145406772197698132087739672027415079864610060823929761 * 307698297626867294275209 := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogP4 * (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625) (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625 : Int) * 2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 = (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625 : Int) * 2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 := rfl
  have hBridge19 : (q11EdgeS004G010082F03LogP4 * (q11EdgeS004G010082F03LogY ^ 2)) = q11EdgeS004G010082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 4 q11EdgeS004G010082F03LogP4 q11EdgeS004G010082F03LogP5 q11EdgeS004G010082F03LogP4_exact hBridge19
theorem q11EdgeS004G010082F03LogP6_exact : (q11EdgeS004G010082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F03LogP6 := by
  have hBridge1 : q11EdgeS004G010082F03LogP6 = N3.frac (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625) (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241) := rfl
  have hBridge2 : q11EdgeS004G010082F03LogP5 = N3.frac (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625) (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049) := rfl
  have hBridge3 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hInt4 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge8 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge10 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge9.trans hBridge8
  have hInt11 : (2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8827959628607748756299436188906631234063200521675165878167258746064138165746505132856844228515625 : Int) * (24500337541213849225 : Int) * (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 : Int) = (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625 : Int) * 2758198178774860139921751309698868162147208297784176415236586538265122626401400467438613104476215648746953429619595049 * 307698297626867294275209 := rfl
  have hBridge15 : (q11EdgeS004G010082F03LogP5 * (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625) (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625 : Int) * 848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 = (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625 : Int) * 848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 := rfl
  have hBridge19 : (q11EdgeS004G010082F03LogP5 * (q11EdgeS004G010082F03LogY ^ 2)) = q11EdgeS004G010082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03LogY ^ 2) 5 q11EdgeS004G010082F03LogP5 q11EdgeS004G010082F03LogP6 q11EdgeS004G010082F03LogP5_exact hBridge19
def q11EdgeS004G010082F03LogPositive : QI := ⟨((478779987287 : Rat) / 137438953472), ((1915119949149 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082F03LogPositive_exact : logPos q11EdgeS004G010082F03LogArgument q11EdgeS004G010082F03LogK = q11EdgeS004G010082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082F03LogArgument q11EdgeS004G010082F03LogK q11EdgeS004G010082F03LogDown q11EdgeS004G010082F03LogUp q11EdgeS004G010082F03LogY q11EdgeS004G010082F03LogH0 q11EdgeS004G010082F03LogP6 q11EdgeS004G010082F03LogPositive
    q11EdgeS004G010082F03LogDown_exact q11EdgeS004G010082F03LogUp_exact q11EdgeS004G010082F03LogY_exact q11EdgeS004G010082F03LogH0_exact q11EdgeS004G010082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03LogDown = N3.frac (279827688509) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G010082F03LogUp = N3.frac (1119310754037) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082F03LogY = N3.frac (4949781565) (554705595453) := rfl
  have hBridge7 : q11EdgeS004G010082F03LogH0 = N3.frac (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516) (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591) := rfl
  have hBridge8 : q11EdgeS004G010082F03LogP6 = N3.frac (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625) (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (279827688509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279827688508 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (554705595453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554705595452 rfl
  have hInt15 : (0 : Int) * 554705595453 ≤ (4949781565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4949781565 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G010082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4949781565 : Int) * (70795632318503556728014014508705212006234917542284694240081964377654181767247786474424206662186761555834554508725458516 : Int) * (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) = (350422915732647113479255488076831590407878259910095887531219391365499366856682214278161282126242214936120596097276906208669057540 : Int) * 554705595453 * 70793753255221410257991616948937616161778346309793861324405721148804814077635945330924403014889534984505138026902939591 := rfl
  have hBridge21 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0) = N3.frac (350422915732647113479255488076831590407878259910095887531219391365499366856682214278161282126242214936120596097276906208669057540) (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (350422915732647113479255488076831590407878259910095887531219391365499366856682214278161282126242214936120596097276906208669057540 : Int) * (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) = (700845831465294226958510976153663180815756519820191775062438782730998733713364428556322564252484429872241192194553812417338115080 : Int) * 1 * 39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) = N3.frac (700845831465294226958510976153663180815756519820191775062438782730998733713364428556322564252484429872241192194553812417338115080) (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (470774691646141983168797029071754962731490501907423603205950814339073871010888201814954400268910041665429226905725973958958134532947873964008851396024173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4949781565 : Int) * (216287990701098696742368191596732453264696426394574059804843351658048302999270267743119544899810508066791914306640625 : Int) * (470774691646141983168797029071754962731490501907423603205950814339073871010888201814954400268910041665429226905725973958958134532947873964008851396024173 : Int) = (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * 554705595453 * 848692884126550240870510364975521415819826552391349459838546443780168346739808782245690206012096161283445619192510774052586857154606539840241 := rfl
  have hBridge31 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) = N3.frac (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125) (470774691646141983168797029071754962731490501907423603205950814339073871010888201814954400268910041665429226905725973958958134532947873964008851396024173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (554705595453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4949781565 : Int) * (4949781565 : Int) * (307698297626867294275209 : Int) = (24500337541213849225 : Int) * 554705595453 * 554705595453 := rfl
  have hBridge36 : (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) = N3.frac (24500337541213849225) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G010082F03LogY ^ 2) = (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogY) := pow_two q11EdgeS004G010082F03LogY
  have hBridge38 : (q11EdgeS004G010082F03LogY ^ 2) = N3.frac (24500337541213849225) (307698297626867294275209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 307698297626867294275209 - (24500337541213849225 : Int) * 1) * (307698297626867294275209 : Int) = (307673797289326080425984 : Int) * 1 * 307698297626867294275209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2)) = N3.frac (307673797289326080425984) (307698297626867294275209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (470774691646141983168797029071754962731490501907423603205950814339073871010888201814954400268910041665429226905725973958958134532947873964008851396024173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (307698297626867294275209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (470737206424611189038582232709013263058288225124526226855366349373654967462701897997684015988396228677806876914542766845879405439157718075332734744526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (307673797289326080425984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * 307698297626867294275209 * (470737206424611189038582232709013263058288225124526226855366349373654967462701897997684015988396228677806876914542766845879405439157718075332734744526848 : Int) = (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * 470774691646141983168797029071754962731490501907423603205950814339073871010888201814954400268910041665429226905725973958958134532947873964008851396024173 * (307673797289326080425984 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))) = N3.frac (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125) (470737206424611189038582232709013263058288225124526226855366349373654967462701897997684015988396228677806876914542766845879405439157718075332734744526848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (470737206424611189038582232709013263058288225124526226855366349373654967462701897997684015988396228677806876914542766845879405439157718075332734744526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * (235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 : Int) = (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * 1 * 470737206424611189038582232709013263058288225124526226855366349373654967462701897997684015988396228677806876914542766845879405439157718075332734744526848 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2)))) = N3.frac (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125) (235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G010082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G010082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G010082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G010082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1119310754037 : Int) * 274877906944 - (279827688509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G010082F03LogUp - q11EdgeS004G010082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1119310754036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (279827688509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1119310754036 : Int) = (1 : Int) * 1099511627776 * (279827688509 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G010082F03LogUp - q11EdgeS004G010082F03LogDown) / q11EdgeS004G010082F03LogDown) = N3.frac (1) (1119310754036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((700845831465294226958510976153663180815756519820191775062438782730998733713364428556322564252484429872241192194553812417338115080 : Int) * 235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 - (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * 39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723) * (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) = (323447847421983188896872185919703507521721739608998930840547824918549601967626847677662274276084673000735112085148381678282204300221424581855720730342455 : Int) * 39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 * 235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) = N3.frac (323447847421983188896872185919703507521721739608998930840547824918549601967626847677662274276084673000735112085148381678282204300221424581855720730342455) (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G010082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((323447847421983188896872185919703507521721739608998930840547824918549601967626847677662274276084673000735112085148381678282204300221424581855720730342455 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648) * (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 : Int) = (6020956523453206571896463118985954700373272518281707651135251175830311292488994503396285345457303086060582012690437111277827092308888841844778293592670154759310829877383 : Int) * 18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogK : Rat) * L2.lo)) = N3.frac (6020956523453206571896463118985954700373272518281707651135251175830311292488994503396285345457303086060582012690437111277827092308888841844778293592670154759310829877383) (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((700845831465294226958510976153663180815756519820191775062438782730998733713364428556322564252484429872241192194553812417338115080 : Int) * 235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 + (1070578309103189754380899629207894211406818436689242097249221119749819674065322179727507278936271824822290406126069522705078125 : Int) * 39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723) * (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) = (323447847421983188896872350788763109412943914267541828856256381568588852110909824057714715748314479060350790121269337864143226932943967996562217312373705 : Int) * 39269691053790349458513642231542727468769613969175849051638582751207649612208004025346976109302847928598197717751148639261743279723 * 235368603212305594519291116354506631529144112562263113427683174686827483731350948998842007994198114338903438457271383422939702719578859037666367372263424 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) = N3.frac (323447847421983188896872350788763109412943914267541828856256381568588852110909824057714715748314479060350790121269337864143226932943967996562217312373705) (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1119310754036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((323447847421983188896872350788763109412943914267541828856256381568588852110909824057714715748314479060350790121269337864143226932943967996562217312373705 : Int) * 1119310754036 + (1 : Int) * 18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648) * (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) = (323447847438174744621677470254176940019758679781622438778447263848571603611219573778302919873591434334777899229716435687082397051862120537716591546518473 : Int) * 18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 * 1119310754036 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogUp - q11EdgeS004G010082F03LogDown) / q11EdgeS004G010082F03LogDown)) = N3.frac (323447847438174744621677470254176940019758679781622438778447263848571603611219573778302919873591434334777899229716435687082397051862120537716591546518473) (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G010082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((323447847438174744621677470254176940019758679781622438778447263848571603611219573778302919873591434334777899229716435687082397051862120537716591546518473 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648) * (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 : Int) = (6020956523454750718988845759497582954919243818403883684257945183919996093620552993038912034112591484488411465226289002607523558426527446826552877062367523259972827809657 : Int) * 18123382447347530777985415959297010627744096667294259733931604450885716247314023072910834615553254804095564761209896523566357109407572145900310287664283648 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogUp - q11EdgeS004G010082F03LogDown) / q11EdgeS004G010082F03LogDown)) + ((q11EdgeS004G010082F03LogK : Rat) * L2.hi)) = N3.frac (6020956523454750718988845759497582954919243818403883684257945183919996093620552993038912034112591484488411465226289002607523558426527446826552877062367523259972827809657) (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3830239898296 : Int) * 1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 ≤ (6020956523453206571896463118985954700373272518281707651135251175830311292488994503396285345457303086060582012690437111277827092308888841844778293592670154759310829877383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1229922461363734349831915507926479424061378954353744550209440760179797642628649815686644771204401544199208564457317370785002550576478415729500510642884050426796816990208 rfl
  have hInt114 : (6020956523453206571896463118985954700373272518281707651135251175830311292488994503396285345457303086060582012690437111277827092308888841844778293592670154759310829877383 : Int) * 1099511627776 < ((3830239898296 : Int)+1) * 1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498457975280584304989996872224984144410920303620332649147745028059272891821311185987133249230288435744597584187120087593441845386005194986395169561915949573203183009791 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogK : Rat) * L2.lo))) = N3.frac (3830239898296) 1099511627776 := root129_rdn_cert (3830239898296 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3830239898298 : Int)-1) * 1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 < (6020956523454750718988845759497582954919243818403883684257945183919996093620552993038912034112591484488411465226289002607523558426527446826552877062367523259972827809657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199349707790630214195426739809591875901877550327448511903302858867448778895195773689766256880512180464846450575702461406211823422829888884940440704665930525728762232831 rfl
  have hInt118 : (6020956523454750718988845759497582954919243818403883684257945183919996093620552993038912034112591484488411465226289002607523558426527446826552877062367523259972827809657 : Int) * 1099511627776 ≤ (3830239898298 : Int) * 1728380436644318654821912380151463568472299257974077199357185788239070534449961001673778020434689979943806148644437458378444395962483610715895680204800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529030728853688440626485640341871692570421707646628687453882929371621755554765227984011763554177799478959698068734996972232572539653721830955239500134069474271237767168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogUp - q11EdgeS004G010082F03LogDown) / q11EdgeS004G010082F03LogDown)) + ((q11EdgeS004G010082F03LogK : Rat) * L2.hi))) = N3.frac (3830239898298) 1099511627776 := root129_rup_cert (3830239898298 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G010082F03LogPositive.lo = N3.frac (478779987287) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G010082F03LogPositive.hi = N3.frac (1915119949149) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3830239898296 : Int) * 137438953472 = (478779987287 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogK : Rat) * L2.lo))) = q11EdgeS004G010082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3830239898298 : Int) * 549755813888 = (1915119949149 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082F03LogY * q11EdgeS004G010082F03LogP6) / ((1 : Rat) - (q11EdgeS004G010082F03LogY ^ 2))))) + ((q11EdgeS004G010082F03LogUp - q11EdgeS004G010082F03LogDown) / q11EdgeS004G010082F03LogDown)) + ((q11EdgeS004G010082F03LogK : Rat) * L2.hi))) = q11EdgeS004G010082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G010082F03LogValue : QI := ⟨((478779987287 : Rat) / 137438953472), ((1915119949149 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082F03LogValue_exact : logI q11EdgeS004G010082F03LogArgument = q11EdgeS004G010082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082F03LogArgument q11EdgeS004G010082F03LogK q11EdgeS004G010082F03LogPositive q11EdgeS004G010082F03LogValue q11EdgeS004G010082F03LogK_exact q11EdgeS004G010082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03LogArgument = N3.frac (241684567152202159911510765446295168336441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (241684567152202159911510765446295168336441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241684567152202159911510765446295168336440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F03LogPositive.lo = N3.frac (478779987287) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G010082F03LogPositive.hi = N3.frac (1915119949149) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G010082F03LogValue.lo = N3.frac (478779987287) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G010082F03LogValue.hi = N3.frac (1915119949149) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (478779987287 : Int) * 137438953472 = (478779987287 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G010082F03LogPositive.lo = q11EdgeS004G010082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1915119949149 : Int) * 549755813888 = (1915119949149 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G010082F03LogPositive.hi = q11EdgeS004G010082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082F03AtanMagnitude : Rat := ((162755223075293132743 : Rat) / 19093929831250000000)
def q11EdgeS004G010082F03AtanReduced : Rat := ((19093929831250000000 : Rat) / 162755223075293132743)
def q11EdgeS004G010082F03AtanRatio : Rat := ((19093929831250000000 : Rat) / 162755223075293132743)
def q11EdgeS004G010082F03AtanDown : Rat := ((128991238945 : Rat) / 1099511627776)
def q11EdgeS004G010082F03AtanUp : Rat := ((64495619473 : Rat) / 549755813888)
def q11EdgeS004G010082F03AtanIndex : Nat := 0
theorem q11EdgeS004G010082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082F03AtanArgument = q11EdgeS004G010082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082F03AtanArgument = N3.frac (162755223075293132743) (19093929831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (0 : Int) * 19093929831250000000 ≤ (162755223075293132743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162755223075293132743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082F03AtanMagnitude = N3.frac (162755223075293132743) (19093929831250000000) := rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (162755223075293132743 : Int) * 19093929831250000000 = (162755223075293132743 : Int) * 19093929831250000000 := rfl
  have hBridge11 : q11EdgeS004G010082F03AtanArgument = q11EdgeS004G010082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082F03AtanMagnitude = q11EdgeS004G010082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G010082F03AtanMagnitude = N3.frac (162755223075293132743) (19093929831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (1 : Int) * 19093929831250000000 < (162755223075293132743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143661293244043132742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19093929831250000000 * (162755223075293132743 : Int) = (19093929831250000000 : Int) * 1 * (162755223075293132743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082F03AtanMagnitude) = N3.frac (19093929831250000000) (162755223075293132743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082F03AtanReduced = N3.frac (19093929831250000000) (162755223075293132743) := rfl
  have hInt14 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19093929831250000000 : Int) * 162755223075293132743 = (19093929831250000000 : Int) * 162755223075293132743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082F03AtanMagnitude) = q11EdgeS004G010082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082F03AtanIndex_exact : atIdx q11EdgeS004G010082F03AtanReduced = q11EdgeS004G010082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G010082F03AtanReduced = N3.frac (19093929831250000000) (162755223075293132743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (162755223075293132743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162755223075293132742 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (19093929831250000000 : Int) * 8 < (1 : Int) * 162755223075293132743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10003784425293132742 rfl
  have hBridge13 : q11EdgeS004G010082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G010082F03AtanIndex]
theorem q11EdgeS004G010082F03AtanRatio_exact : (q11EdgeS004G010082F03AtanReduced - (q11EdgeS004G010082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082F03AtanReduced * ((q11EdgeS004G010082F03AtanIndex : Rat) / 4)) = q11EdgeS004G010082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G010082F03AtanReduced = N3.frac (19093929831250000000) (162755223075293132743) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G010082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G010082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G010082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19093929831250000000 : Int) * 1 - (0 : Int) * 162755223075293132743) * (162755223075293132743 : Int) = (19093929831250000000 : Int) * 162755223075293132743 * 1 := rfl
  have hBridge16 : (q11EdgeS004G010082F03AtanReduced - ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (19093929831250000000) (162755223075293132743) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19093929831250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 162755223075293132743 * 1 := rfl
  have hBridge22 : (q11EdgeS004G010082F03AtanReduced * ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082F03AtanReduced * ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19093929831250000000 : Int) * 1 * (162755223075293132743 : Int) = (19093929831250000000 : Int) * 162755223075293132743 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F03AtanReduced - ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F03AtanReduced * ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19093929831250000000) (162755223075293132743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082F03AtanRatio = N3.frac (19093929831250000000) (162755223075293132743) := rfl
  have hInt35 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (162755223075293132743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19093929831250000000 : Int) * 162755223075293132743 = (19093929831250000000 : Int) * 162755223075293132743 := rfl
  have hBridge38 : ((q11EdgeS004G010082F03AtanReduced - ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F03AtanReduced * ((q11EdgeS004G010082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082F03AtanDown_exact : rdn q11EdgeS004G010082F03AtanRatio = q11EdgeS004G010082F03AtanDown := by
  have hBridge1 : q11EdgeS004G010082F03AtanRatio = N3.frac (19093929831250000000) (162755223075293132743) := rfl
  have hInt2 : 0 < (162755223075293132743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128991238945 : Int) * 162755223075293132743 ≤ (19093929831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146498281230083723865 rfl
  have hInt4 : (19093929831250000000 : Int) * 1099511627776 < ((128991238945 : Int)+1) * 162755223075293132743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16256941845209408877 rfl
  have hBridge5 : (rdn q11EdgeS004G010082F03AtanRatio) = N3.frac (128991238945) 1099511627776 := root129_rdn_cert (128991238945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128991238945 : Int) * 1099511627776 = (128991238945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082F03AtanRatio) = q11EdgeS004G010082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082F03AtanUp_exact : rup q11EdgeS004G010082F03AtanRatio = q11EdgeS004G010082F03AtanUp := by
  have hBridge1 : q11EdgeS004G010082F03AtanRatio = N3.frac (19093929831250000000) (162755223075293132743) := rfl
  have hInt2 : 0 < (162755223075293132743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128991238946 : Int)-1) * 162755223075293132743 < (19093929831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146498281230083723864 rfl
  have hInt4 : (19093929831250000000 : Int) * 1099511627776 ≤ (128991238946 : Int) * 162755223075293132743 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16256941845209408878 rfl
  have hBridge5 : (rup q11EdgeS004G010082F03AtanRatio) = N3.frac (128991238946) 1099511627776 := root129_rup_cert (128991238946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F03AtanUp = N3.frac (64495619473) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128991238946 : Int) * 549755813888 = (64495619473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082F03AtanRatio) = q11EdgeS004G010082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082F03AtanH0 : Rat := ((1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G010082F03AtanH1 : Rat := ((489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G010082F03AtanH2 : Rat := ((1212515234917366813304895435754211957269571417047243390140644728368263669893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082F03AtanH3 : Rat := ((143157248339782148840714218549344819051839968779199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082F03AtanH4 : Rat := ((13148435358239826159350711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F03AtanP1 : Rat := ((16638739724566084713025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082F03AtanP2 : Rat := ((276847659621853468579836867312520596604650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082F03AtanP3 : Rat := ((4606396151803283354115197350372171380627903102247272938433511890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082F03AtanP4 : Rat := ((76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082F03AtanP5 : Rat := ((1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082F03AtanP6 : Rat := ((21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082F03AtanH6_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 6 0 = q11EdgeS004G010082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082F03AtanH5_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 5 1 = q11EdgeS004G010082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16638739724566084713025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH6)) = q11EdgeS004G010082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F03AtanDown ^ 2) 5 0 q11EdgeS004G010082F03AtanH6 q11EdgeS004G010082F03AtanH5 q11EdgeS004G010082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c33d5028a843adcd : q11EdgeS004G010082F03AtanH4 = N3.frac (13148435358239826159350711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanH4_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 4 2 = q11EdgeS004G010082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH4 = N3.frac (13148435358239826159350711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c33d5028a843adcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16638739724566084713025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16638739724566084713025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH5) = N3.frac (-16638739724566084713025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16638739724566084713025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13148435358239826159350711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH5)) = N3.frac (13148435358239826159350711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13148435358239826159350711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13148435358239826159350711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH5)) = q11EdgeS004G010082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F03AtanDown ^ 2) 4 1 q11EdgeS004G010082F03AtanH5 q11EdgeS004G010082F03AtanH4 q11EdgeS004G010082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b8fc0b763466393 : q11EdgeS004G010082F03AtanH3 = N3.frac (143157248339782148840714218549344819051839968779199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanH3_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 3 3 = q11EdgeS004G010082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH3 = N3.frac (143157248339782148840714218549344819051839968779199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b8fc0b763466393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F03AtanH4 = N3.frac (13148435358239826159350711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c33d5028a843adcd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16638739724566084713025 : Int) * (13148435358239826159350711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-218773393711034294492939984223885699156764710775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH4) = N3.frac (-218773393711034294492939984223885699156764710775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-218773393711034294492939984223885699156764710775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143157248339782148840714218549344819051839968779199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH4)) = N3.frac (143157248339782148840714218549344819051839968779199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143157248339782148840714218549344819051839968779199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143157248339782148840714218549344819051839968779199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH4)) = q11EdgeS004G010082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F03AtanDown ^ 2) 3 2 q11EdgeS004G010082F03AtanH4 q11EdgeS004G010082F03AtanH3 q11EdgeS004G010082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fedfcc6d9899ec91 : q11EdgeS004G010082F03AtanH2 = N3.frac (1212515234917366813304895435754211957269571417047243390140644728368263669893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanH2_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 2 4 = q11EdgeS004G010082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH2 = N3.frac (1212515234917366813304895435754211957269571417047243390140644728368263669893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fedfcc6d9899ec91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F03AtanH3 = N3.frac (143157248339782148840714218549344819051839968779199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b8fc0b763466393
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16638739724566084713025 : Int) * (143157248339782148840714218549344819051839968779199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2381956194810705419265946452126114839774984697512109567525673825504366975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH3) = N3.frac (-2381956194810705419265946452126114839774984697512109567525673825504366975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2381956194810705419265946452126114839774984697512109567525673825504366975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212515234917366813304895435754211957269571417047243390140644728368263669893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH3)) = N3.frac (1212515234917366813304895435754211957269571417047243390140644728368263669893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212515234917366813304895435754211957269571417047243390140644728368263669893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212515234917366813304895435754211957269571417047243390140644728368263669893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH3)) = q11EdgeS004G010082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F03AtanDown ^ 2) 2 3 q11EdgeS004G010082F03AtanH3 q11EdgeS004G010082F03AtanH2 q11EdgeS004G010082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eccd2ad8feff560d : q11EdgeS004G010082F03AtanH1 = N3.frac (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanH1_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 1 5 = q11EdgeS004G010082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH1 = N3.frac (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eccd2ad8feff560d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F03AtanH2 = N3.frac (1212515234917366813304895435754211957269571417047243390140644728368263669893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fedfcc6d9899ec91
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16638739724566084713025 : Int) * (1212515234917366813304895435754211957269571417047243390140644728368263669893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4034945081172233878562418692529651375662712782708981655682701351249462682120301909124182447491265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH2) = N3.frac (-4034945081172233878562418692529651375662712782708981655682701351249462682120301909124182447491265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4034945081172233878562418692529651375662712782708981655682701351249462682120301909124182447491265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH2)) = N3.frac (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH2)) = q11EdgeS004G010082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F03AtanDown ^ 2) 1 4 q11EdgeS004G010082F03AtanH2 q11EdgeS004G010082F03AtanH1 q11EdgeS004G010082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_337cc4da38ec3f04 : q11EdgeS004G010082F03AtanH0 = N3.frac (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanH0_exact : hsum (-q11EdgeS004G010082F03AtanDown ^ 2) 0 6 = q11EdgeS004G010082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge8 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (-16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F03AtanH0 = N3.frac (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_337cc4da38ec3f04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F03AtanH1 = N3.frac (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eccd2ad8feff560d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16638739724566084713025 : Int) * (489378060216557995154687595432636887097562031881677808202083910055683293973207665146180059634857791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8142634170856336995308521420975467007361919996375479743096142056636328336826021559008146398266202895935965542904920427775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH1) = N3.frac (-8142634170856336995308521420975467007361919996375479743096142056636328336826021559008146398266202895935965542904920427775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8142634170856336995308521420975467007361919996375479743096142056636328336826021559008146398266202895935965542904920427775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH1)) = N3.frac (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F03AtanDown ^ 2)) * q11EdgeS004G010082F03AtanH1)) = q11EdgeS004G010082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F03AtanDown ^ 2) 0 5 q11EdgeS004G010082F03AtanH1 q11EdgeS004G010082F03AtanH0 q11EdgeS004G010082F03AtanH1_exact hBridge33
theorem q11EdgeS004G010082F03AtanP0_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c4ca40238e563ffa : q11EdgeS004G010082F03AtanP1 = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanP1_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP1 = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4ca40238e563ffa
  have hBridge2 : q11EdgeS004G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge10 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16638739724566084713025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03AtanP0 * (q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16638739724566084713025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16638739724566084713025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F03AtanP0 * (q11EdgeS004G010082F03AtanDown ^ 2)) = q11EdgeS004G010082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03AtanDown ^ 2) 0 q11EdgeS004G010082F03AtanP0 q11EdgeS004G010082F03AtanP1 q11EdgeS004G010082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e10790f6b0b873d8 : q11EdgeS004G010082F03AtanP2 = N3.frac (276847659621853468579836867312520596604650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanP2_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP2 = N3.frac (276847659621853468579836867312520596604650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e10790f6b0b873d8
  have hBridge2 : q11EdgeS004G010082F03AtanP1 = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4ca40238e563ffa
  have hBridge3 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge10 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16638739724566084713025 : Int) * (16638739724566084713025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (276847659621853468579836867312520596604650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03AtanP1 * (q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (276847659621853468579836867312520596604650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276847659621853468579836867312520596604650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (276847659621853468579836867312520596604650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F03AtanP1 * (q11EdgeS004G010082F03AtanDown ^ 2)) = q11EdgeS004G010082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03AtanDown ^ 2) 1 q11EdgeS004G010082F03AtanP1 q11EdgeS004G010082F03AtanP2 q11EdgeS004G010082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f57adcdf89d8c5ef : q11EdgeS004G010082F03AtanP3 = N3.frac (4606396151803283354115197350372171380627903102247272938433511890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanP3_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP3 = N3.frac (4606396151803283354115197350372171380627903102247272938433511890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f57adcdf89d8c5ef
  have hBridge2 : q11EdgeS004G010082F03AtanP2 = N3.frac (276847659621853468579836867312520596604650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e10790f6b0b873d8
  have hBridge3 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge10 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276847659621853468579836867312520596604650625 : Int) * (16638739724566084713025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4606396151803283354115197350372171380627903102247272938433511890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03AtanP2 * (q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (4606396151803283354115197350372171380627903102247272938433511890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4606396151803283354115197350372171380627903102247272938433511890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4606396151803283354115197350372171380627903102247272938433511890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F03AtanP2 * (q11EdgeS004G010082F03AtanDown ^ 2)) = q11EdgeS004G010082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03AtanDown ^ 2) 2 q11EdgeS004G010082F03AtanP2 q11EdgeS004G010082F03AtanP3 q11EdgeS004G010082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e36da660977acbcd : q11EdgeS004G010082F03AtanP4 = N3.frac (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanP4_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP4 = N3.frac (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e36da660977acbcd
  have hBridge2 : q11EdgeS004G010082F03AtanP3 = N3.frac (4606396151803283354115197350372171380627903102247272938433511890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f57adcdf89d8c5ef
  have hBridge3 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge10 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4606396151803283354115197350372171380627903102247272938433511890625 : Int) * (16638739724566084713025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03AtanP3 * (q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F03AtanP3 * (q11EdgeS004G010082F03AtanDown ^ 2)) = q11EdgeS004G010082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03AtanDown ^ 2) 3 q11EdgeS004G010082F03AtanP3 q11EdgeS004G010082F03AtanP4 q11EdgeS004G010082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_502e3b134236213b : q11EdgeS004G010082F03AtanP5 = N3.frac (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanP5_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP5 = N3.frac (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_502e3b134236213b
  have hBridge2 : q11EdgeS004G010082F03AtanP4 = N3.frac (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e36da660977acbcd
  have hBridge3 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge10 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76644626638097635421417519019504055079866086423133398483327035361310513759147378312890625 : Int) * (16638739724566084713025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03AtanP4 * (q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F03AtanP4 * (q11EdgeS004G010082F03AtanDown ^ 2)) = q11EdgeS004G010082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03AtanDown ^ 2) 4 q11EdgeS004G010082F03AtanP4 q11EdgeS004G010082F03AtanP5 q11EdgeS004G010082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd3b3be879a318f2 : q11EdgeS004G010082F03AtanP6 = N3.frac (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanP6_exact : (q11EdgeS004G010082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G010082F03AtanP6 = N3.frac (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd3b3be879a318f2
  have hBridge2 : q11EdgeS004G010082F03AtanP5 = N3.frac (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_502e3b134236213b
  have hBridge3 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128991238945 : Int) * (128991238945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16638739724566084713025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F03AtanDown ^ 2) = (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanDown) := pow_two q11EdgeS004G010082F03AtanDown
  have hBridge10 : (q11EdgeS004G010082F03AtanDown ^ 2) = N3.frac (16638739724566084713025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1275269993917851049752144924578811863229315277166716536883924213551117093042905541274411601075621298111337890625 : Int) * (16638739724566084713025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F03AtanP5 * (q11EdgeS004G010082F03AtanDown ^ 2)) = N3.frac (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F03AtanP5 * (q11EdgeS004G010082F03AtanDown ^ 2)) = q11EdgeS004G010082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F03AtanDown ^ 2) 5 q11EdgeS004G010082F03AtanP5 q11EdgeS004G010082F03AtanP6 q11EdgeS004G010082F03AtanP5_exact hBridge19
def q11EdgeS004G010082F03AtanSeries : QI := ⟨((3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Rat) / (9009 * 2 ^ 520)), ((3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G010082F03AtanShifted : QI := ⟨((3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Rat) / (9009 * 2 ^ 520)), ((3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G010082F03AtanPositive : QI := ⟨((4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G010082F03AtanValue : QI := ⟨((1598704527137 : Rat) / 1099511627776), ((1598704527139 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_52280c0367ccb355 : q11EdgeS004G010082F03AtanSeries.lo = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e814a26b5f1db76 : q11EdgeS004G010082F03AtanSeries.hi = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanSeries_exact : atser q11EdgeS004G010082F03AtanRatio = q11EdgeS004G010082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082F03AtanRatio q11EdgeS004G010082F03AtanDown q11EdgeS004G010082F03AtanUp q11EdgeS004G010082F03AtanH0 q11EdgeS004G010082F03AtanP6 q11EdgeS004G010082F03AtanSeries
    q11EdgeS004G010082F03AtanDown_exact q11EdgeS004G010082F03AtanUp_exact q11EdgeS004G010082F03AtanH0_exact q11EdgeS004G010082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03AtanDown = N3.frac (128991238945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F03AtanUp = N3.frac (64495619473) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082F03AtanH0 = N3.frac (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_337cc4da38ec3f04
  have hBridge7 : q11EdgeS004G010082F03AtanP6 = N3.frac (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dd3b3be879a318f2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128991238945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128991238945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (128991238945 : Int) * (1781356531343371315636243464777111761903124194434276414648550792026032473720844926319336083424869314289144932634209092481793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (229779385980749191217093695467259114446615840906282388100109113412198955478054941118148400110817771674869396825155193329410563925028385 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanH0) = N3.frac (229779385980749191217093695467259114446615840906282388100109113412198955478054941118148400110817771674869396825155193329410563925028385) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128991238945 : Int) * (21218885507348097502762494317718098874444470006105549101340430054881889146752329401765639298887888804836187799393489371813261962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) = N3.frac (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) / (13 : Rat)) = N3.frac (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((229779385980749191217093695467259114446615840906282388100109113412198955478054941118148400110817771674869396825155193329410563925028385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanH0) - ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) / (13 : Rat))) = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((229779385980749191217093695467259114446615840906282388100109113412198955478054941118148400110817771674869396825155193329410563925028385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2737050330624935998269994702120980039064602184691446493021433432998329226681731892598500483693529937591215172014459313636882421775104332275390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3611221022857101607621303573001742286930664896970654306278557471190529192328477867418861746185784088490132951674409877350746147361936035682285213964789698178005 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanH0) + ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) / (13 : Rat))) = N3.frac (3611221022857101607621303573001742286930664896970654306278557471190529192328477867418861746185784088490132951674409877350746147361936035682285213964789698178005) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64495619473 : Int) * 1099511627776 - (128991238945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G010082F03AtanUp - q11EdgeS004G010082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3611221022857101607621303573001742286930664896970654306278557471190529192328477867418861746185784088490132951674409877350746147361936035682285213964789698178005 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanH0) + ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F03AtanUp - q11EdgeS004G010082F03AtanDown)) = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082F03AtanSeries.lo = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52280c0367ccb355
  have hBridge52 : q11EdgeS004G010082F03AtanSeries.hi = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e814a26b5f1db76
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanH0) - ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) / (13 : Rat))) = q11EdgeS004G010082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanH0) + ((q11EdgeS004G010082F03AtanDown * q11EdgeS004G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F03AtanUp - q11EdgeS004G010082F03AtanDown)) = q11EdgeS004G010082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_923a2244619e8e72 : q11EdgeS004G010082F03AtanShifted.lo = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cf2923118b38c04 : q11EdgeS004G010082F03AtanShifted.hi = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanShifted_exact : atanS q11EdgeS004G010082F03AtanReduced = q11EdgeS004G010082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082F03AtanReduced q11EdgeS004G010082F03AtanRatio q11EdgeS004G010082F03AtanIndex q11EdgeS004G010082F03AtanSeries q11EdgeS004G010082F03AtanShifted
    q11EdgeS004G010082F03AtanIndex_exact q11EdgeS004G010082F03AtanRatio_exact q11EdgeS004G010082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03AtanSeries.lo = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52280c0367ccb355
  have hBridge5 : q11EdgeS004G010082F03AtanSeries.hi = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e814a26b5f1db76
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G010082F03AtanSeries.lo) = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G010082F03AtanSeries.hi) = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G010082F03AtanShifted.lo = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_923a2244619e8e72
  have hBridge17 : q11EdgeS004G010082F03AtanShifted.hi = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf2923118b38c04
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G010082F03AtanSeries.lo) = q11EdgeS004G010082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G010082F03AtanSeries.hi) = q11EdgeS004G010082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G010082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_79db5e24061ed6c9 : q11EdgeS004G010082F03AtanPositive.lo = N3.frac (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1895ffc91ea51d1a : q11EdgeS004G010082F03AtanPositive.hi = N3.frac (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F03AtanPositive_exact : atanP q11EdgeS004G010082F03AtanMagnitude = q11EdgeS004G010082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082F03AtanMagnitude q11EdgeS004G010082F03AtanReduced q11EdgeS004G010082F03AtanShifted q11EdgeS004G010082F03AtanPositive
    q11EdgeS004G010082F03AtanReduced_exact q11EdgeS004G010082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03AtanMagnitude = N3.frac (162755223075293132743) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (1 : Int) * 19093929831250000000 < (162755223075293132743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143661293244043132742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082F03AtanShifted.lo = N3.frac (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_923a2244619e8e72
  have hBridge24 : q11EdgeS004G010082F03AtanShifted.hi = N3.frac (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf2923118b38c04
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3611221022885225440311100347014259096373871532219143426945826196288619337377742841413889014657447926172631950842588758173218899627601126495179922127114066373589 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F03AtanShifted.hi) = N3.frac (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3611221022853308055863057411708140074273525218636510767650575126351201485590342183110680865782642566819733719180908453122334106753235316645704919360256006771755 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F03AtanShifted.lo) = N3.frac (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082F03AtanPositive.lo = N3.frac (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79db5e24061ed6c9
  have hBridge46 : q11EdgeS004G010082F03AtanPositive.hi = N3.frac (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1895ffc91ea51d1a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F03AtanShifted.hi) = q11EdgeS004G010082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F03AtanShifted.lo) = q11EdgeS004G010082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082F03AtanValue_exact : atanI q11EdgeS004G010082F03AtanArgument = q11EdgeS004G010082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082F03AtanArgument q11EdgeS004G010082F03AtanMagnitude q11EdgeS004G010082F03AtanPositive q11EdgeS004G010082F03AtanValue
    q11EdgeS004G010082F03AtanMagnitude_exact q11EdgeS004G010082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03AtanArgument = N3.frac (162755223075293132743) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (0 : Int) * 19093929831250000000 ≤ (162755223075293132743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162755223075293132743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F03AtanPositive.lo = N3.frac (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79db5e24061ed6c9
  have hBridge10 : q11EdgeS004G010082F03AtanPositive.hi = N3.frac (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1895ffc91ea51d1a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1598704527137 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1835869412192136376910290244701121657337874641647357434015121682553012732084340386796072036800274149543174527079175809422810366201065379146662611915970852800112748749737951232 rfl
  have hInt13 : (4287881721652904760110432696995822621190319285620100423601308086934806163096905956149821678712202666547046215834852300117052280429096885380937439678705427262001865995989749307 : Int) * 1099511627776 < ((1598704527137 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1113128186461497833784592353170862418894098177632839634830375510964794205096630919698265989376132905634059286651343058549393460221122771455081058589297985599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G010082F03AtanPositive.lo) = N3.frac (1598704527137) 1099511627776 := root129_rdn_cert (1598704527137 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1598704527139 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2233652161249894809386176103714467758525368384307719491752197403659631844461865777464298148988023727097730561077769192312662780317180586228593870275281938105878453218101428223 rfl
  have hInt17 : (4287881721655948639104673967118962067392218449279190784055028363432160236418294912368800040340055971198957816059202076887201601894367923195517983458229436748400820249394999749 : Int) * 1099511627776 ≤ (1598704527139 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 715345437403739401308706494157516317706604434972477577093299789858175092719105529030039877188383328079503252652749675659541046105007564373149800229986900294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G010082F03AtanPositive.hi) = N3.frac (1598704527139) 1099511627776 := root129_rup_cert (1598704527139 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082F03AtanValue.lo = N3.frac (1598704527137) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G010082F03AtanValue.hi = N3.frac (1598704527139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598704527137 : Int) * 1099511627776 = (1598704527137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082F03AtanPositive.lo) = q11EdgeS004G010082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598704527139 : Int) * 1099511627776 = (1598704527139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082F03AtanPositive.hi) = q11EdgeS004G010082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082F03 : EV := ⟨⟨((2843307186435 : Rat) / 549755813888), ((2843307186439 : Rat) / 549755813888)⟩, ⟨((478779987287 : Rat) / 274877906944), ((1915119949149 : Rat) / 1099511627776)⟩, ⟨((1598704527137 : Rat) / 1099511627776), ((1598704527139 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G010082F03AtU_exact : edge q11EdgeS004G010082F03U q11EdgeS004G010082Y = q11EdgeS004G010082F03 := by
  refine q11Edge082_exact q11EdgeS004G010082F03U q11EdgeS004G010082Y q11EdgeS004G010082F03LogArgument q11EdgeS004G010082F03AtanArgument q11EdgeS004G010082F03LogValue q11EdgeS004G010082F03AtanValue q11EdgeS004G010082F03
    q11EdgeS004G010082F03LogArgument_exact q11EdgeS004G010082F03AtanArgument_exact q11EdgeS004G010082F03LogValue_exact q11EdgeS004G010082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F03U = N3.frac (488265669225879398229) (86133886866642605000) := rfl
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
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (488265669225879398229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488265669225879398229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082F03LogValue.lo = N3.frac (478779987287) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G010082F03LogValue.hi = N3.frac (1915119949149) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (478779987287 : Int) * (274877906944 : Int) = (478779987287 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) = N3.frac (478779987287) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1915119949149 : Int) * (1099511627776 : Int) = (1915119949149 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) = N3.frac (1915119949149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082F03AtanValue.lo = N3.frac (1598704527137) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G010082F03AtanValue.hi = N3.frac (1598704527139) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((478779987287 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (203902080343 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) - (1 : Rat)) = N3.frac (203902080343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23676302538854009714895749120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (488265669225879398229 : Int) * (203902080343 : Int) * (23676302538854009714895749120000 : Int) = (99558385715223923672518049912547 : Int) * 86133886866642605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) - (1 : Rat))) = N3.frac (99558385715223923672518049912547) (23676302538854009714895749120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1598704527137 : Int) * (1183815126942700485744787456 : Int) = (1144708202327084604586171875 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.lo) = N3.frac (1144708202327084604586171875) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23676302538854009714895749120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23676302538854009714895749120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((99558385715223923672518049912547 : Int) * 1183815126942700485744787456 + (1144708202327084604586171875 : Int) * 23676302538854009714895749120000) * (23676302538854009714895749120000 : Int) = (122452549761765615764241487412547 : Int) * 23676302538854009714895749120000 * 1183815126942700485744787456 := rfl
  have hBridge57 : ((q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.lo)) = N3.frac (122452549761765615764241487412547) (23676302538854009714895749120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1915119949149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (815608321373 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) - (1 : Rat)) = N3.frac (815608321373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (488265669225879398229 : Int) * (815608321373 : Int) * (94705210155416038859582996480000 : Int) = (398233542861383960359298079048417 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) - (1 : Rat))) = N3.frac (398233542861383960359298079048417) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (1598704527139 : Int) * (1183815126942700485744787456 : Int) = (1144708202328516649323515625 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.hi) = N3.frac (1144708202328516649323515625) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5570894715024472874093117440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((398233542861383960359298079048417 : Int) * 1183815126942700485744787456 + (1144708202328516649323515625 : Int) * 94705210155416038859582996480000) * (5570894715024472874093117440000 : Int) = (28812364649862664253245842885201 : Int) * 94705210155416038859582996480000 * 1183815126942700485744787456 := rfl
  have hBridge77 : ((q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.hi)) = N3.frac (28812364649862664253245842885201) (5570894715024472874093117440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23676302538854009714895749120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5686614372870 : Int) * 23676302538854009714895749120000 ≤ (122452549761765615764241487412547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14869933371346199463312041705472 rfl
  have hInt80 : (122452549761765615764241487412547 : Int) * 1099511627776 < ((5686614372870 : Int)+1) * 23676302538854009714895749120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8806369167507810251583707414527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.lo))) = N3.frac (5686614372870) 1099511627776 := root129_rdn_cert (5686614372870 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5570894715024472874093117440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5686614372878 : Int)-1) * 5570894715024472874093117440000 < (28812364649862664253245842885201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3491825315973391044988136062975 rfl
  have hInt84 : (28812364649862664253245842885201 : Int) * 1099511627776 ≤ (5686614372878 : Int) * 5570894715024472874093117440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2079069399051081829104981377024 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.hi))) = N3.frac (5686614372878) 1099511627776 := root129_rup_cert (5686614372878 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082F03.g.lo = N3.frac (2843307186435) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5686614372870 : Int) * 549755813888 = (2843307186435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.lo))) = q11EdgeS004G010082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082F03.g.hi = N3.frac (2843307186439) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5686614372878 : Int) * 549755813888 = (2843307186439 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F03AtanValue.hi))) = q11EdgeS004G010082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082F03.l.lo = N3.frac (478779987287) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (478779987287 : Int) * 274877906944 = (478779987287 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.lo) = q11EdgeS004G010082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082F03.l.hi = N3.frac (1915119949149) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1915119949149 : Int) * 1099511627776 = (1915119949149 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F03LogValue.hi) = q11EdgeS004G010082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082F03.a.lo = N3.frac (1598704527137) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1598704527137 : Int) * 1099511627776 = (1598704527137 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G010082F03AtanValue.lo = q11EdgeS004G010082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082F03.a.hi = N3.frac (1598704527139) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1598704527139 : Int) * 1099511627776 = (1598704527139 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G010082F03AtanValue.hi = q11EdgeS004G010082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082F03_exact : edge (q11EdgeS004G010082X + frequencyEdge 3) q11EdgeS004G010082Y = q11EdgeS004G010082F03 := by
  rw [q11EdgeS004G010082F03U_exact]
  exact q11EdgeS004G010082F03AtU_exact

end Li2Lean.P0.Q11Data
end
