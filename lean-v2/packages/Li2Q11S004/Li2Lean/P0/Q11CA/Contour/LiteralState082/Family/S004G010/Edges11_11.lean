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
def q11EdgeS004G010082F02U : Rat := ((402131782359236793229 : Rat) / 86133886866642605000)
def q11EdgeS004G010082F02LogArgument : Rat := ((164991173791022875652626744265455300246441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082F02AtanArgument : Rat := ((402131782359236793229 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082F02U_exact : q11EdgeS004G010082X + frequencyEdge 2 = q11EdgeS004G010082F02U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 2 + (5 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (402131782359236793229 : Int) * 86133886866642605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G010082X + frequencyEdge 2) = N3.frac (402131782359236793229) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082F02U = N3.frac (402131782359236793229) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (402131782359236793229 : Int) * 86133886866642605000 = (402131782359236793229 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X + frequencyEdge 2) = q11EdgeS004G010082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082F02LogArgument_exact : q11EdgeS004G010082F02U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082F02LogArgument := by
  have hBridge1 : q11EdgeS004G010082F02U = N3.frac (402131782359236793229) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (402131782359236793229 : Int) * (402131782359236793229 : Int) * (7419046466755587434695464801186025000000 : Int) = (161709970383416587771337681765455300246441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082F02U * q11EdgeS004G010082F02U) = N3.frac (161709970383416587771337681765455300246441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02U ^ 2) = (q11EdgeS004G010082F02U * q11EdgeS004G010082F02U) := pow_two q11EdgeS004G010082F02U
  have hBridge8 : (q11EdgeS004G010082F02U ^ 2) = N3.frac (161709970383416587771337681765455300246441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((161709970383416587771337681765455300246441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (164991173791022875652626744265455300246441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082F02U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (164991173791022875652626744265455300246441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082F02LogArgument = N3.frac (164991173791022875652626744265455300246441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164991173791022875652626744265455300246441 : Int) * 7419046466755587434695464801186025000000 = (164991173791022875652626744265455300246441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082F02U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082F02AtanArgument_exact : q11EdgeS004G010082F02U / q11EdgeS004G010082Y = q11EdgeS004G010082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G010082F02U = N3.frac (402131782359236793229) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (402131782359236793229 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (402131782359236793229 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082F02U / q11EdgeS004G010082Y) = N3.frac (402131782359236793229) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082F02AtanArgument = N3.frac (402131782359236793229) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402131782359236793229 : Int) * 57281789493750000000 = (402131782359236793229 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082F02U / q11EdgeS004G010082Y) = q11EdgeS004G010082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082F02LogK : Int := 5
def q11EdgeS004G010082F02LogDown : Rat := ((764121587577 : Rat) / 1099511627776)
def q11EdgeS004G010082F02LogUp : Rat := ((382060793789 : Rat) / 549755813888)
def q11EdgeS004G010082F02LogY : Rat := ((-335390040199 : Rat) / 1863633215353)
theorem q11EdgeS004G010082F02LogK_exact : logRed q11EdgeS004G010082F02LogArgument = q11EdgeS004G010082F02LogK := by
  have hBridge1 : q11EdgeS004G010082F02LogArgument = N3.frac (164991173791022875652626744265455300246441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-406063206309327431630938397321818996839 : Int) * 164991173791022875652626744265455300246441 + (9030384880662502861200353380696940205124 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082F02LogArgument.num = (164991173791022875652626744265455300246441 : Int) ∧ q11EdgeS004G010082F02LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-406063206309327431630938397321818996839) (9030384880662502861200353380696940205124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 164991173791022875652626744265455300246441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (164991173791022875652626744265455300246441 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 164991173791022875652626744265455300246441 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (118704743468089398955127436818976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164991173791022875652626744265455300246441 : Int) * 1 * (118704743468089398955127436818976400000000 : Int) = (164991173791022875652626744265455300246441 : Int) * 7419046466755587434695464801186025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082F02LogArgument / pow2z (4 : Int)) = N3.frac (164991173791022875652626744265455300246441) (118704743468089398955127436818976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (118704743468089398955127436818976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118704743468089398955127436818976399999999 rfl
  have hInt41 : (4 : Int) * 118704743468089398955127436818976400000000 < (164991173791022875652626744265455300246441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20154547500711031137370485520460300739322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G010082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G010082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 164991173791022875652626744265455300246441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G010082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G010082F02LogDown_exact : rdn (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK) = q11EdgeS004G010082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogArgument = N3.frac (164991173791022875652626744265455300246441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237409486936178797910254873637952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164991173791022875652626744265455300246441 : Int) * 1 * (237409486936178797910254873637952800000000 : Int) = (164991173791022875652626744265455300246441 : Int) * 7419046466755587434695464801186025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK) = N3.frac (164991173791022875652626744265455300246441) (237409486936178797910254873637952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (237409486936178797910254873637952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (764121587577 : Int) * 237409486936178797910254873637952800000000 ≤ (164991173791022875652626744265455300246441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126486127760665904528011563538792260745216 rfl
  have hInt18 : (164991173791022875652626744265455300246441 : Int) * 1099511627776 < ((764121587577 : Int)+1) * 237409486936178797910254873637952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110923359175512893382243310099160539254783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK)) = N3.frac (764121587577) 1099511627776 := root129_rdn_cert (764121587577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F02LogDown = N3.frac (764121587577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764121587577 : Int) * 1099511627776 = (764121587577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK)) = q11EdgeS004G010082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F02LogUp_exact : rup (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK) = q11EdgeS004G010082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogArgument = N3.frac (164991173791022875652626744265455300246441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237409486936178797910254873637952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164991173791022875652626744265455300246441 : Int) * 1 * (237409486936178797910254873637952800000000 : Int) = (164991173791022875652626744265455300246441 : Int) * 7419046466755587434695464801186025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK) = N3.frac (164991173791022875652626744265455300246441) (237409486936178797910254873637952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (237409486936178797910254873637952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((764121587578 : Int)-1) * 237409486936178797910254873637952800000000 < (164991173791022875652626744265455300246441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126486127760665904528011563538792260745215 rfl
  have hInt18 : (164991173791022875652626744265455300246441 : Int) * 1099511627776 ≤ (764121587578 : Int) * 237409486936178797910254873637952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110923359175512893382243310099160539254784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK)) = N3.frac (764121587578) 1099511627776 := root129_rup_cert (764121587578 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F02LogUp = N3.frac (382060793789) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764121587578 : Int) * 549755813888 = (382060793789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082F02LogArgument / pow2z q11EdgeS004G010082F02LogK)) = q11EdgeS004G010082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F02LogY_exact : logCoordinate q11EdgeS004G010082F02LogDown = q11EdgeS004G010082F02LogY := by
  have hBridge1 : q11EdgeS004G010082F02LogDown = N3.frac (764121587577) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((764121587577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-335390040199 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082F02LogDown - (1 : Rat)) = N3.frac (-335390040199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((764121587577 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1863633215353 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082F02LogDown + (1 : Rat)) = N3.frac (1863633215353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-335390040199 : Int) * 1099511627776 * (1863633215353 : Int) = (-335390040199 : Int) * 1099511627776 * (1863633215353 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082F02LogDown - (1 : Rat)) / (q11EdgeS004G010082F02LogDown + (1 : Rat))) = N3.frac (-335390040199) (1863633215353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082F02LogDown = ((q11EdgeS004G010082F02LogDown - (1 : Rat)) / (q11EdgeS004G010082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082F02LogDown = N3.frac (-335390040199) (1863633215353) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt23 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-335390040199 : Int) * 1863633215353 = (-335390040199 : Int) * 1863633215353 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082F02LogDown = q11EdgeS004G010082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082F02LogH0 : Rat := ((252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516 : Rat) / 250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255)
def q11EdgeS004G010082F02LogH1 : Rat := ((24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661 : Rat) / 72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695)
def q11EdgeS004G010082F02LogH2 : Rat := ((4246041415256876054343947721594390960357618976618881261326193550518461550496 : Rat) / 20738046900723424727973787971170360470055827123785625581384587854623506421855)
def q11EdgeS004G010082F02LogH3 : Rat := ((175011318570272728461963159765118775498853718343225 : Rat) / 1194199715910405861092004351871359471209483920665219)
def q11EdgeS004G010082F02LogH4 : Rat := ((39216794686618755547697108 : Rat) / 343839747375329166216546291)
def q11EdgeS004G010082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F02LogP1 : Rat := ((112486479064686835959601 : Rat) / 3473128761366961274914609)
def q11EdgeS004G010082F02LogP2 : Rat := ((12653207972370229833676592216222329026504079201 : Rat) / 12062623393034402637292973251225853244540241622881)
def q11EdgeS004G010082F02LogP3 : Rat := ((1423314813685152426882464122779216556049891236789966433264359740358801 : Rat) / 41895044243885706521159167618525980747587529543001263800776945160855568529)
def q11EdgeS004G010082F02LogP4 : Rat := ((160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401 : Rat) / 145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161)
def q11EdgeS004G010082F02LogP5 : Rat := ((18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001 : Rat) / 505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049)
def q11EdgeS004G010082F02LogP6 : Rat := ((2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601 : Rat) / 1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841)
theorem q11EdgeS004G010082F02LogH6_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 6 0 = q11EdgeS004G010082F02LogH6 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082F02LogH5_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 5 1 = q11EdgeS004G010082F02LogH5 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112486479064686835959601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3473128761366961274914609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH6)) = q11EdgeS004G010082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 5 0 q11EdgeS004G010082F02LogH6 q11EdgeS004G010082F02LogH5 q11EdgeS004G010082F02LogH6_exact hBridge32
theorem q11EdgeS004G010082F02LogH4_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 4 2 = q11EdgeS004G010082F02LogH4 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH4 = N3.frac (39216794686618755547697108) (343839747375329166216546291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38204416375036574024060699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112486479064686835959601 : Int) * (1 : Int) * (38204416375036574024060699 : Int) = (112486479064686835959601 : Int) * 3473128761366961274914609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH5) = N3.frac (112486479064686835959601) (38204416375036574024060699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38204416375036574024060699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343839747375329166216546291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38204416375036574024060699 + (112486479064686835959601 : Int) * 9) * (343839747375329166216546291 : Int) = (39216794686618755547697108 : Int) * 9 * 38204416375036574024060699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH5)) = N3.frac (39216794686618755547697108) (343839747375329166216546291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343839747375329166216546291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343839747375329166216546291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39216794686618755547697108 : Int) * 343839747375329166216546291 = (39216794686618755547697108 : Int) * 343839747375329166216546291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH5)) = q11EdgeS004G010082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 4 1 q11EdgeS004G010082F02LogH5 q11EdgeS004G010082F02LogH4 q11EdgeS004G010082F02LogH5_exact hBridge32
theorem q11EdgeS004G010082F02LogH3_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 3 3 = q11EdgeS004G010082F02LogH3 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH3 = N3.frac (175011318570272728461963159765118775498853718343225) (1194199715910405861092004351871359471209483920665219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F02LogH4 = N3.frac (39216794686618755547697108) (343839747375329166216546291) := rfl
  have hInt19 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343839747375329166216546291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194199715910405861092004351871359471209483920665219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112486479064686835959601 : Int) * (39216794686618755547697108 : Int) * (1194199715910405861092004351871359471209483920665219 : Int) = (4411359154500462591676823783495993897498872533908 : Int) * 3473128761366961274914609 * 343839747375329166216546291 := rfl
  have hBridge23 : ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH4) = N3.frac (4411359154500462591676823783495993897498872533908) (1194199715910405861092004351871359471209483920665219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194199715910405861092004351871359471209483920665219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1194199715910405861092004351871359471209483920665219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1194199715910405861092004351871359471209483920665219 + (4411359154500462591676823783495993897498872533908 : Int) * 7) * (1194199715910405861092004351871359471209483920665219 : Int) = (175011318570272728461963159765118775498853718343225 : Int) * 7 * 1194199715910405861092004351871359471209483920665219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH4)) = N3.frac (175011318570272728461963159765118775498853718343225) (1194199715910405861092004351871359471209483920665219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1194199715910405861092004351871359471209483920665219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1194199715910405861092004351871359471209483920665219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175011318570272728461963159765118775498853718343225 : Int) * 1194199715910405861092004351871359471209483920665219 = (175011318570272728461963159765118775498853718343225 : Int) * 1194199715910405861092004351871359471209483920665219 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH4)) = q11EdgeS004G010082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 3 2 q11EdgeS004G010082F02LogH4 q11EdgeS004G010082F02LogH3 q11EdgeS004G010082F02LogH4_exact hBridge32
theorem q11EdgeS004G010082F02LogH2_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 2 4 = q11EdgeS004G010082F02LogH2 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH2 = N3.frac (4246041415256876054343947721594390960357618976618881261326193550518461550496) (20738046900723424727973787971170360470055827123785625581384587854623506421855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F02LogH3 = N3.frac (175011318570272728461963159765118775498853718343225) (1194199715910405861092004351871359471209483920665219) := rfl
  have hInt19 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1194199715910405861092004351871359471209483920665219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4147609380144684945594757594234072094011165424757125116276917570924701284371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112486479064686835959601 : Int) * (175011318570272728461963159765118775498853718343225 : Int) * (4147609380144684945594757594234072094011165424757125116276917570924701284371 : Int) = (19686407022438221749838025472063773269290710372351229009855195918752053225 : Int) * 3473128761366961274914609 * 1194199715910405861092004351871359471209483920665219 := rfl
  have hBridge23 : ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH3) = N3.frac (19686407022438221749838025472063773269290710372351229009855195918752053225) (4147609380144684945594757594234072094011165424757125116276917570924701284371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4147609380144684945594757594234072094011165424757125116276917570924701284371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20738046900723424727973787971170360470055827123785625581384587854623506421855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4147609380144684945594757594234072094011165424757125116276917570924701284371 + (19686407022438221749838025472063773269290710372351229009855195918752053225 : Int) * 5) * (20738046900723424727973787971170360470055827123785625581384587854623506421855 : Int) = (4246041415256876054343947721594390960357618976618881261326193550518461550496 : Int) * 5 * 4147609380144684945594757594234072094011165424757125116276917570924701284371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH3)) = N3.frac (4246041415256876054343947721594390960357618976618881261326193550518461550496) (20738046900723424727973787971170360470055827123785625581384587854623506421855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20738046900723424727973787971170360470055827123785625581384587854623506421855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20738046900723424727973787971170360470055827123785625581384587854623506421855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4246041415256876054343947721594390960357618976618881261326193550518461550496 : Int) * 20738046900723424727973787971170360470055827123785625581384587854623506421855 = (4246041415256876054343947721594390960357618976618881261326193550518461550496 : Int) * 20738046900723424727973787971170360470055827123785625581384587854623506421855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH3)) = q11EdgeS004G010082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 2 3 q11EdgeS004G010082F02LogH3 q11EdgeS004G010082F02LogH2 q11EdgeS004G010082F02LogH3_exact hBridge32
theorem q11EdgeS004G010082F02LogH1_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 1 5 = q11EdgeS004G010082F02LogH1 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH1 = N3.frac (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661) (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F02LogH2 = N3.frac (4246041415256876054343947721594390960357618976618881261326193550518461550496) (20738046900723424727973787971170360470055827123785625581384587854623506421855) := rfl
  have hInt19 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20738046900723424727973787971170360470055827123785625581384587854623506421855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112486479064686835959601 : Int) * (4246041415256876054343947721594390960357618976618881261326193550518461550496 : Int) * (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) = (477622248765085852398956946226936803419966022071285277689208340588784804942504287625845142477512096 : Int) * 3473128761366961274914609 * 20738046900723424727973787971170360470055827123785625581384587854623506421855 := rfl
  have hBridge23 : ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH2) = N3.frac (477622248765085852398956946226936803419966022071285277689208340588784804942504287625845142477512096) (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 + (477622248765085852398956946226936803419966022071285277689208340588784804942504287625845142477512096 : Int) * 3) * (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) = (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661 : Int) * 3 * 72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH2)) = N3.frac (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661) (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661 : Int) * 72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 = (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661 : Int) * 72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH2)) = q11EdgeS004G010082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 1 4 q11EdgeS004G010082F02LogH2 q11EdgeS004G010082F02LogH1 q11EdgeS004G010082F02LogH2_exact hBridge32
theorem q11EdgeS004G010082F02LogH0_exact : hsum (q11EdgeS004G010082F02LogY ^ 2) 0 6 = q11EdgeS004G010082F02LogH0 := by
  have hBridge1 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt2 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge6 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge8 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F02LogH0 = N3.frac (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516) (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F02LogH1 = N3.frac (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661) (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695) := rfl
  have hInt19 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112486479064686835959601 : Int) * (24486257963924918605423219631037514543027399839044232209925734052626955888567485851524326085229638661 : Int) * (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) = (2754372943831561666462533071796846859980857771637396213423851394682242562186378372071211065442972529988205027886174423734261 : Int) * 3473128761366961274914609 * 72025907145479498259072788054431733218822301450918840796709577136114513250874944691695442828256379695 := rfl
  have hBridge23 : ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH1) = N3.frac (2754372943831561666462533071796846859980857771637396213423851394682242562186378372071211065442972529988205027886174423734261) (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 + (2754372943831561666462533071796846859980857771637396213423851394682242562186378372071211065442972529988205027886174423734261 : Int) * 1) * (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) = (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516 : Int) * 1 * 250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH1)) = N3.frac (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516) (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516 : Int) * 250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 = (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516 : Int) * 250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F02LogY ^ 2) * q11EdgeS004G010082F02LogH1)) = q11EdgeS004G010082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 0 5 q11EdgeS004G010082F02LogH1 q11EdgeS004G010082F02LogH0 q11EdgeS004G010082F02LogH1_exact hBridge32
theorem q11EdgeS004G010082F02LogP0_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F02LogP0 := by
  have hBridge1 : q11EdgeS004G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082F02LogP1_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F02LogP1 := by
  have hBridge1 : q11EdgeS004G010082F02LogP1 = N3.frac (112486479064686835959601) (3473128761366961274914609) := rfl
  have hBridge2 : q11EdgeS004G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt4 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge8 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge10 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (112486479064686835959601 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1 * 3473128761366961274914609 := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogP0 * (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112486479064686835959601 : Int) * 3473128761366961274914609 = (112486479064686835959601 : Int) * 3473128761366961274914609 := rfl
  have hBridge19 : (q11EdgeS004G010082F02LogP0 * (q11EdgeS004G010082F02LogY ^ 2)) = q11EdgeS004G010082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 0 q11EdgeS004G010082F02LogP0 q11EdgeS004G010082F02LogP1 q11EdgeS004G010082F02LogP0_exact hBridge19
theorem q11EdgeS004G010082F02LogP2_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F02LogP2 := by
  have hBridge1 : q11EdgeS004G010082F02LogP2 = N3.frac (12653207972370229833676592216222329026504079201) (12062623393034402637292973251225853244540241622881) := rfl
  have hBridge2 : q11EdgeS004G010082F02LogP1 = N3.frac (112486479064686835959601) (3473128761366961274914609) := rfl
  have hBridge3 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt4 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge8 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge10 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge9.trans hBridge8
  have hInt11 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12062623393034402637292973251225853244540241622881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112486479064686835959601 : Int) * (112486479064686835959601 : Int) * (12062623393034402637292973251225853244540241622881 : Int) = (12653207972370229833676592216222329026504079201 : Int) * 3473128761366961274914609 * 3473128761366961274914609 := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogP1 * (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (12653207972370229833676592216222329026504079201) (12062623393034402637292973251225853244540241622881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12062623393034402637292973251225853244540241622881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12062623393034402637292973251225853244540241622881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12653207972370229833676592216222329026504079201 : Int) * 12062623393034402637292973251225853244540241622881 = (12653207972370229833676592216222329026504079201 : Int) * 12062623393034402637292973251225853244540241622881 := rfl
  have hBridge19 : (q11EdgeS004G010082F02LogP1 * (q11EdgeS004G010082F02LogY ^ 2)) = q11EdgeS004G010082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 1 q11EdgeS004G010082F02LogP1 q11EdgeS004G010082F02LogP2 q11EdgeS004G010082F02LogP1_exact hBridge19
theorem q11EdgeS004G010082F02LogP3_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F02LogP3 := by
  have hBridge1 : q11EdgeS004G010082F02LogP3 = N3.frac (1423314813685152426882464122779216556049891236789966433264359740358801) (41895044243885706521159167618525980747587529543001263800776945160855568529) := rfl
  have hBridge2 : q11EdgeS004G010082F02LogP2 = N3.frac (12653207972370229833676592216222329026504079201) (12062623393034402637292973251225853244540241622881) := rfl
  have hBridge3 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt4 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge8 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge10 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge9.trans hBridge8
  have hInt11 : (12062623393034402637292973251225853244540241622881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41895044243885706521159167618525980747587529543001263800776945160855568529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12653207972370229833676592216222329026504079201 : Int) * (112486479064686835959601 : Int) * (41895044243885706521159167618525980747587529543001263800776945160855568529 : Int) = (1423314813685152426882464122779216556049891236789966433264359740358801 : Int) * 12062623393034402637292973251225853244540241622881 * 3473128761366961274914609 := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogP2 * (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (1423314813685152426882464122779216556049891236789966433264359740358801) (41895044243885706521159167618525980747587529543001263800776945160855568529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41895044243885706521159167618525980747587529543001263800776945160855568529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41895044243885706521159167618525980747587529543001263800776945160855568529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1423314813685152426882464122779216556049891236789966433264359740358801 : Int) * 41895044243885706521159167618525980747587529543001263800776945160855568529 = (1423314813685152426882464122779216556049891236789966433264359740358801 : Int) * 41895044243885706521159167618525980747587529543001263800776945160855568529 := rfl
  have hBridge19 : (q11EdgeS004G010082F02LogP2 * (q11EdgeS004G010082F02LogY ^ 2)) = q11EdgeS004G010082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 2 q11EdgeS004G010082F02LogP2 q11EdgeS004G010082F02LogP3 q11EdgeS004G010082F02LogP2_exact hBridge19
theorem q11EdgeS004G010082F02LogP4_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F02LogP4 := by
  have hBridge1 : q11EdgeS004G010082F02LogP4 = N3.frac (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401) (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161) := rfl
  have hBridge2 : q11EdgeS004G010082F02LogP3 = N3.frac (1423314813685152426882464122779216556049891236789966433264359740358801) (41895044243885706521159167618525980747587529543001263800776945160855568529) := rfl
  have hBridge3 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt4 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge8 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge10 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge9.trans hBridge8
  have hInt11 : (41895044243885706521159167618525980747587529543001263800776945160855568529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1423314813685152426882464122779216556049891236789966433264359740358801 : Int) * (112486479064686835959601 : Int) * (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 : Int) = (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401 : Int) * 41895044243885706521159167618525980747587529543001263800776945160855568529 * 3473128761366961274914609 := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogP3 * (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401) (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401 : Int) * 145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 = (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401 : Int) * 145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 := rfl
  have hBridge19 : (q11EdgeS004G010082F02LogP3 * (q11EdgeS004G010082F02LogY ^ 2)) = q11EdgeS004G010082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 3 q11EdgeS004G010082F02LogP3 q11EdgeS004G010082F02LogP4 q11EdgeS004G010082F02LogP3_exact hBridge19
theorem q11EdgeS004G010082F02LogP5_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F02LogP5 := by
  have hBridge1 : q11EdgeS004G010082F02LogP5 = N3.frac (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001) (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049) := rfl
  have hBridge2 : q11EdgeS004G010082F02LogP4 = N3.frac (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401) (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161) := rfl
  have hBridge3 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt4 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge8 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge10 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge9.trans hBridge8
  have hInt11 : (145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160103671992053542950034851529939239861036791032985139210306472421314450383824472292880798401 : Int) * (112486479064686835959601 : Int) * (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 : Int) = (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001 : Int) * 145506883122180804563783410210973198421863235254381496559009246739625279294696857963021096622740161 * 3473128761366961274914609 := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogP4 * (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001) (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001 : Int) * 505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 = (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001 : Int) * 505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 := rfl
  have hBridge19 : (q11EdgeS004G010082F02LogP4 * (q11EdgeS004G010082F02LogY ^ 2)) = q11EdgeS004G010082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 4 q11EdgeS004G010082F02LogP4 q11EdgeS004G010082F02LogP5 q11EdgeS004G010082F02LogP4_exact hBridge19
theorem q11EdgeS004G010082F02LogP6_exact : (q11EdgeS004G010082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F02LogP6 := by
  have hBridge1 : q11EdgeS004G010082F02LogP6 = N3.frac (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601) (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841) := rfl
  have hBridge2 : q11EdgeS004G010082F02LogP5 = N3.frac (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001) (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049) := rfl
  have hBridge3 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hInt4 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge8 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge10 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge9.trans hBridge8
  have hInt11 : (505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18009498347713618992604425967111517729467548644656805509463170563176964727795533019319125989777319396554457861398001 : Int) * (112486479064686835959601 : Int) * (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 : Int) = (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601 : Int) * 505364140748507020711962691544957731191493728272891235263449008308433291428761579091570162642549484869129110012552869912049 * 3473128761366961274914609 := rfl
  have hBridge15 : (q11EdgeS004G010082F02LogP5 * (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601) (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601 : Int) * 1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 = (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601 : Int) * 1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 := rfl
  have hBridge19 : (q11EdgeS004G010082F02LogP5 * (q11EdgeS004G010082F02LogY ^ 2)) = q11EdgeS004G010082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02LogY ^ 2) 5 q11EdgeS004G010082F02LogP5 q11EdgeS004G010082F02LogP6 q11EdgeS004G010082F02LogP5_exact hBridge19
def q11EdgeS004G010082F02LogPositive : QI := ⟨((1705255365123 : Rat) / 549755813888), ((3410510731193 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F02LogPositive_exact : logPos q11EdgeS004G010082F02LogArgument q11EdgeS004G010082F02LogK = q11EdgeS004G010082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082F02LogArgument q11EdgeS004G010082F02LogK q11EdgeS004G010082F02LogDown q11EdgeS004G010082F02LogUp q11EdgeS004G010082F02LogY q11EdgeS004G010082F02LogH0 q11EdgeS004G010082F02LogP6 q11EdgeS004G010082F02LogPositive
    q11EdgeS004G010082F02LogDown_exact q11EdgeS004G010082F02LogUp_exact q11EdgeS004G010082F02LogY_exact q11EdgeS004G010082F02LogH0_exact q11EdgeS004G010082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F02LogDown = N3.frac (764121587577) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F02LogUp = N3.frac (382060793789) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082F02LogY = N3.frac (-335390040199) (1863633215353) := rfl
  have hBridge7 : q11EdgeS004G010082F02LogH0 = N3.frac (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516) (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255) := rfl
  have hBridge8 : q11EdgeS004G010082F02LogP6 = N3.frac (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601) (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (764121587577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764121587576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1863633215353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863633215352 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-335390040199 : Int) * 1 < (0 : Int) * 1863633215353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335390040198 rfl
  have hBridge16 : q11EdgeS004G010082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082F02LogY) = N3.frac (335390040199) (1863633215353) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-335390040199) (1863633215353))
  have hInt18 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-335390040199 : Int) * (252909622614342536918884065386550923799770253266718557668831110507356721819423360022398441573504967540207114484099845030198516 : Int) * (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) = (-84823368495338262931180168292215858807165531070089148125368565882404182216249261136911862859732783876636254275608042171007950650190144684 : Int) * 1863633215353 * 250155249670510975252421532314754076939789395495081161455407259112674479257236981650327230508061995010218909456213670606464255 := rfl
  have hBridge22 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0) = N3.frac (-84823368495338262931180168292215858807165531070089148125368565882404182216249261136911862859732783876636254275608042171007950650190144684) (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-84823368495338262931180168292215858807165531070089148125368565882404182216249261136911862859732783876636254275608042171007950650190144684 : Int) * (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) = (-169646736990676525862360336584431717614331062140178296250737131764808364432498522273823725719465567753272508551216084342015901300380289368 : Int) * 1 * 466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) = N3.frac (-169646736990676525862360336584431717614331062140178296250737131764808364432498522273823725719465567753272508551216084342015901300380289368) (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3271039202335205395379033928679043425824769664576292778975863654423223043881024047303361782859221725153490493258020741969628020787177693440642591518846252830873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335390040199 : Int) * (2025825058855600166158855039848349651460337028230487696893490793407274092620366270014355547862510049093405462046054404576238678272218157601 : Int) * (3271039202335205395379033928679043425824769664576292778975863654423223043881024047303361782859221725153490493258020741969628020787177693440642591518846252830873 : Int) = (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * 1863633215353 * 1755194732197140870830338362088021694766637868881119727875653037490597376827093722561388078069348926899765693466889326811990785656041736787815223841 := rfl
  have hBridge32 : ((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) = N3.frac (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599) (3271039202335205395379033928679043425824769664576292778975863654423223043881024047303361782859221725153490493258020741969628020787177693440642591518846252830873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1863633215353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-335390040199 : Int) * (-335390040199 : Int) * (3473128761366961274914609 : Int) = (112486479064686835959601 : Int) * 1863633215353 * 1863633215353 := rfl
  have hBridge37 : (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) = N3.frac (112486479064686835959601) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082F02LogY ^ 2) = (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogY) := pow_two q11EdgeS004G010082F02LogY
  have hBridge39 : (q11EdgeS004G010082F02LogY ^ 2) = N3.frac (112486479064686835959601) (3473128761366961274914609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3473128761366961274914609 - (112486479064686835959601 : Int) * 1) * (3473128761366961274914609 : Int) = (3360642282302274438955008 : Int) * 1 * 3473128761366961274914609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2)) = N3.frac (3360642282302274438955008) (3473128761366961274914609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3271039202335205395379033928679043425824769664576292778975863654423223043881024047303361782859221725153490493258020741969628020787177693440642591518846252830873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3473128761366961274914609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3165097929196679027824680686387486102726075202356977130938555503997104373331302335595651416373133597302397447920306398321034441597182898533746788785813901541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3360642282302274438955008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * 3473128761366961274914609 * (3165097929196679027824680686387486102726075202356977130938555503997104373331302335595651416373133597302397447920306398321034441597182898533746788785813901541376 : Int) = (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * 3271039202335205395379033928679043425824769664576292778975863654423223043881024047303361782859221725153490493258020741969628020787177693440642591518846252830873 * (3360642282302274438955008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))) = N3.frac (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599) (3165097929196679027824680686387486102726075202356977130938555503997104373331302335595651416373133597302397447920306398321034441597182898533746788785813901541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3165097929196679027824680686387486102726075202356977130938555503997104373331302335595651416373133597302397447920306398321034441597182898533746788785813901541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * (1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 : Int) = (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * 1 * 3165097929196679027824680686387486102726075202356977130938555503997104373331302335595651416373133597302397447920306398321034441597182898533746788785813901541376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2)))) = N3.frac (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599) (1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G010082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G010082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((382060793789 : Int) * 1099511627776 - (764121587577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082F02LogUp - q11EdgeS004G010082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (764121587577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (764121587577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (764121587577 : Int) = (1 : Int) * 1099511627776 * (764121587577 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082F02LogUp - q11EdgeS004G010082F02LogDown) / q11EdgeS004G010082F02LogDown) = N3.frac (1) (764121587577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-169646736990676525862360336584431717614331062140178296250737131764808364432498522273823725719465567753272508551216084342015901300380289368 : Int) * 1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 - (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * 466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015) * (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) = (-95020333009687996214797212732978118897353718831457225988588363536845785608493645601139319057410861091169973276977335479593521161447342104118366297555548483554659 : Int) * 466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 * 1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) = N3.frac (-95020333009687996214797212732978118897353718831457225988588363536845785608493645601139319057410861091169973276977335479593521161447342104118366297555548483554659) (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-95020333009687996214797212732978118897353718831457225988588363536845785608493645601139319057410861091169973276977335479593521161447342104118366297555548483554659 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520) * (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 : Int) = (15448658621608100630104036685692371637193067214382618736104992915562085980432448345163815891362443507469428734496876322989194613944626615007969737124994213179444516284158229609 : Int) * 261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogK : Rat) * L2.lo)) = N3.frac (15448658621608100630104036685692371637193067214382618736104992915562085980432448345163815891362443507469428734496876322989194613944626615007969737124994213179444516284158229609) (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-169646736990676525862360336584431717614331062140178296250737131764808364432498522273823725719465567753272508551216084342015901300380289368 : Int) * 1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 + (679441547925721280664289471234551736467090074952311466498482804622302062102955892546218395504685913890478721421432355540165699865937875742697107402599 : Int) * 466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015) * (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) = (-95020332785472285399309190113762593389951645797317501254325579592346460083133965107163874517158790574623621693119357410520843833192661148358867302465503040696989 : Int) * 466197632280886862636146151067076333248765261709150278218838359428250349493389459307699996916351171549554108322284659717319405052311707015 * 1582548964598339513912340343193743051363037601178488565469277751998552186665651167797825708186566798651198723960153199160517220798591449266873394392906950770688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) = N3.frac (-95020332785472285399309190113762593389951645797317501254325579592346460083133965107163874517158790574623621693119357410520843833192661148358867302465503040696989) (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (764121587577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-95020332785472285399309190113762593389951645797317501254325579592346460083133965107163874517158790574623621693119357410520843833192661148358867302465503040696989 : Int) * 764121587577 + (1 : Int) * 261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520) * (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) = (-95020332785130558920952873448435951543968180264963104372162945948160994588118775174863129489588837416183510055025427505261894876778645071646614553524300475331229 : Int) * 261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 * 764121587577 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogUp - q11EdgeS004G010082F02LogDown) / q11EdgeS004G010082F02LogDown)) = N3.frac (-95020332785130558920952873448435951543968180264963104372162945948160994588118775174863129489588837416183510055025427505261894876778645071646614553524300475331229) (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-95020332785130558920952873448435951543968180264963104372162945948160994588118775174863129489588837416183510055025427505261894876778645071646614553524300475331229 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520) * (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 : Int) = (15448658625891193840231866088240890723122236284619377151971843265172549010043788382923119844949425965363175481155312632483572994375531450170689052676562930256100868334446396311 : Int) * 261120579158726019795536156626967603474901204194450613302430829079761110799832442686641241850783521777447789453425277861485341431767589129034110074829646877163520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogUp - q11EdgeS004G010082F02LogDown) / q11EdgeS004G010082F02LogDown)) + ((q11EdgeS004G010082F02LogK : Rat) * L2.hi)) = N3.frac (15448658625891193840231866088240890723122236284619377151971843265172549010043788382923119844949425965363175481155312632483572994375531450170689052676562930256100868334446396311) (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3410510730246 : Int) * 4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 ≤ (15448658621608100630104036685692371637193067214382618736104992915562085980432448345163815891362443507469428734496876322989194613944626615007969737124994213179444516284158229609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4050753120228189128154131421712994079085163883652544451767520698923977997616688267550246764555251137555638763648726669391565495358711853347322103742661244671753999337950019584 rfl
  have hInt115 : (15448658621608100630104036685692371637193067214382618736104992915562085980432448345163815891362443507469428734496876322989194613944626615007969737124994213179444516284158229609 : Int) * 1099511627776 < ((3410510730246 : Int)+1) * 4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929726676347853424708725569615581121470660476135408225051914975357354224364979111574227605462439936385549847447183934350754401945204870457802371256378345728246000662049980415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogK : Rat) * L2.lo))) = N3.frac (3410510730246) 1099511627776 := root129_rdn_cert (3410510730246 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3410510731193 : Int)-1) * 4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 < (15448658625891193840231866088240890723122236284619377151971843265172549010043788382923119844949425965363175481155312632483572994375531450170689052676562930256100868334446396311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1827652943274849553647200613065156208406039063677086158976266037816669548332941312972929010530361059112808001903392118003702252163967606401480137925642540454211179724811534335 rfl
  have hInt119 : (15448658625891193840231866088240890723122236284619377151971843265172549010043788382923119844949425965363175481155312632483572994375531450170689052676562930256100868334446396311 : Int) * 1099511627776 ≤ (3410510731193 : Int) * 4980479796576042552862856991328575200555824359787952676819435674281332221981667379124474370017691073941188611095910603742319897303916723805124474999039590400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3152826853301192999215656378263418992149785296110866517843169636464662673648726066151545359487330014828380609192518485738617645139949117403644337073397049945788820275188465664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogUp - q11EdgeS004G010082F02LogDown) / q11EdgeS004G010082F02LogDown)) + ((q11EdgeS004G010082F02LogK : Rat) * L2.hi))) = N3.frac (3410510731193) 1099511627776 := root129_rup_cert (3410510731193 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082F02LogPositive.lo = N3.frac (1705255365123) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G010082F02LogPositive.hi = N3.frac (3410510731193) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3410510730246 : Int) * 549755813888 = (1705255365123 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogK : Rat) * L2.lo))) = q11EdgeS004G010082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3410510731193 : Int) * 1099511627776 = (3410510731193 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082F02LogY * q11EdgeS004G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F02LogY) * q11EdgeS004G010082F02LogP6) / ((1 : Rat) - (q11EdgeS004G010082F02LogY ^ 2))))) + ((q11EdgeS004G010082F02LogUp - q11EdgeS004G010082F02LogDown) / q11EdgeS004G010082F02LogDown)) + ((q11EdgeS004G010082F02LogK : Rat) * L2.hi))) = q11EdgeS004G010082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082F02LogValue : QI := ⟨((1705255365123 : Rat) / 549755813888), ((3410510731193 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F02LogValue_exact : logI q11EdgeS004G010082F02LogArgument = q11EdgeS004G010082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082F02LogArgument q11EdgeS004G010082F02LogK q11EdgeS004G010082F02LogPositive q11EdgeS004G010082F02LogValue q11EdgeS004G010082F02LogK_exact q11EdgeS004G010082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F02LogArgument = N3.frac (164991173791022875652626744265455300246441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (164991173791022875652626744265455300246441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164991173791022875652626744265455300246440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F02LogPositive.lo = N3.frac (1705255365123) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G010082F02LogPositive.hi = N3.frac (3410510731193) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082F02LogValue.lo = N3.frac (1705255365123) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G010082F02LogValue.hi = N3.frac (3410510731193) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1705255365123 : Int) * 549755813888 = (1705255365123 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G010082F02LogPositive.lo = q11EdgeS004G010082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3410510731193 : Int) * 1099511627776 = (3410510731193 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082F02LogPositive.hi = q11EdgeS004G010082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082F02AtanMagnitude : Rat := ((402131782359236793229 : Rat) / 57281789493750000000)
def q11EdgeS004G010082F02AtanReduced : Rat := ((57281789493750000000 : Rat) / 402131782359236793229)
def q11EdgeS004G010082F02AtanRatio : Rat := ((-173004624384236793229 : Rat) / 1665808918930697172916)
def q11EdgeS004G010082F02AtanDown : Rat := ((-57095563005 : Rat) / 549755813888)
def q11EdgeS004G010082F02AtanUp : Rat := ((-114191126009 : Rat) / 1099511627776)
def q11EdgeS004G010082F02AtanIndex : Nat := 1
theorem q11EdgeS004G010082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082F02AtanArgument = q11EdgeS004G010082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082F02AtanArgument = N3.frac (402131782359236793229) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (402131782359236793229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402131782359236793229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082F02AtanMagnitude = N3.frac (402131782359236793229) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (402131782359236793229 : Int) * 57281789493750000000 = (402131782359236793229 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082F02AtanArgument = q11EdgeS004G010082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082F02AtanMagnitude = q11EdgeS004G010082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G010082F02AtanMagnitude = N3.frac (402131782359236793229) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (402131782359236793229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344849992865486793228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (402131782359236793229 : Int) = (57281789493750000000 : Int) * 1 * (402131782359236793229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082F02AtanMagnitude) = N3.frac (57281789493750000000) (402131782359236793229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082F02AtanReduced = N3.frac (57281789493750000000) (402131782359236793229) := rfl
  have hInt14 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 402131782359236793229 = (57281789493750000000 : Int) * 402131782359236793229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082F02AtanMagnitude) = q11EdgeS004G010082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082F02AtanIndex_exact : atIdx q11EdgeS004G010082F02AtanReduced = q11EdgeS004G010082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G010082F02AtanReduced = N3.frac (57281789493750000000) (402131782359236793229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (402131782359236793229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402131782359236793228 rfl
  have hInt12 : (1 : Int) * 402131782359236793229 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56122533590763206771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (402131782359236793229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402131782359236793228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (57281789493750000000 : Int) * 8 < (3 : Int) * 402131782359236793229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748141031127710379686 rfl
  have hBridge25 : q11EdgeS004G010082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082F02AtanIndex]
theorem q11EdgeS004G010082F02AtanRatio_exact : (q11EdgeS004G010082F02AtanReduced - (q11EdgeS004G010082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082F02AtanReduced * ((q11EdgeS004G010082F02AtanIndex : Rat) / 4)) = q11EdgeS004G010082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G010082F02AtanReduced = N3.frac (57281789493750000000) (402131782359236793229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1608527129436947172916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 4 - (1 : Int) * 402131782359236793229) * (1608527129436947172916 : Int) = (-173004624384236793229 : Int) * 402131782359236793229 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082F02AtanReduced - ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-173004624384236793229) (1608527129436947172916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (1 : Int) * (402131782359236793229 : Int) = (14320447373437500000 : Int) * 402131782359236793229 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082F02AtanReduced * ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (14320447373437500000) (402131782359236793229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 402131782359236793229 + (14320447373437500000 : Int) * 1) * (402131782359236793229 : Int) = (416452229732674293229 : Int) * 1 * 402131782359236793229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082F02AtanReduced * ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (416452229732674293229) (402131782359236793229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1608527129436947172916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (402131782359236793229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1665808918930697172916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (416452229732674293229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-173004624384236793229 : Int) * 402131782359236793229 * (1665808918930697172916 : Int) = (-173004624384236793229 : Int) * 1608527129436947172916 * (416452229732674293229 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F02AtanReduced - ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F02AtanReduced * ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-173004624384236793229) (1665808918930697172916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082F02AtanRatio = N3.frac (-173004624384236793229) (1665808918930697172916) := rfl
  have hInt35 : (1665808918930697172916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1665808918930697172916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-173004624384236793229 : Int) * 1665808918930697172916 = (-173004624384236793229 : Int) * 1665808918930697172916 := rfl
  have hBridge38 : ((q11EdgeS004G010082F02AtanReduced - ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F02AtanReduced * ((q11EdgeS004G010082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082F02AtanDown_exact : rdn q11EdgeS004G010082F02AtanRatio = q11EdgeS004G010082F02AtanDown := by
  have hBridge1 : q11EdgeS004G010082F02AtanRatio = N3.frac (-173004624384236793229) (1665808918930697172916) := rfl
  have hInt2 : 0 < (1665808918930697172916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-114191126010 : Int) * 1665808918930697172916 ≤ (-173004624384236793229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 709457130953590016456 rfl
  have hInt4 : (-173004624384236793229 : Int) * 1099511627776 < ((-114191126010 : Int)+1) * 1665808918930697172916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956351787977107156459 rfl
  have hBridge5 : (rdn q11EdgeS004G010082F02AtanRatio) = N3.frac (-114191126010) 1099511627776 := root129_rdn_cert (-114191126010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114191126010 : Int) * 549755813888 = (-57095563005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082F02AtanRatio) = q11EdgeS004G010082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082F02AtanUp_exact : rup q11EdgeS004G010082F02AtanRatio = q11EdgeS004G010082F02AtanUp := by
  have hBridge1 : q11EdgeS004G010082F02AtanRatio = N3.frac (-173004624384236793229) (1665808918930697172916) := rfl
  have hInt2 : 0 < (1665808918930697172916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-114191126009 : Int)-1) * 1665808918930697172916 < (-173004624384236793229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 709457130953590016455 rfl
  have hInt4 : (-173004624384236793229 : Int) * 1099511627776 ≤ (-114191126009 : Int) * 1665808918930697172916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956351787977107156460 rfl
  have hBridge5 : (rup q11EdgeS004G010082F02AtanRatio) = N3.frac (-114191126009) 1099511627776 := root129_rup_cert (-114191126009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F02AtanUp = N3.frac (-114191126009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114191126009 : Int) * 1099511627776 = (-114191126009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082F02AtanRatio) = q11EdgeS004G010082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082F02AtanH0 : Rat := ((193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G010082F02AtanH1 : Rat := ((638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G010082F02AtanH2 : Rat := ((2109496589183260424376697371395991505158299519104018257832378716678174293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G010082F02AtanH3 : Rat := ((996427443366740534239145021415557695266708706871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G010082F02AtanH4 : Rat := ((3295206874106508908771759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G010082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F02AtanP1 : Rat := ((3259903314857924630025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G010082F02AtanP2 : Rat := ((10626969622221685285897477476503533131500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G010082F02AtanP3 : Rat := ((34642893498374938887593677657329804502197749523019253376181265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G010082F02AtanP4 : Rat := ((112932483351622508481802900664447977054380345210385966925742909649363825708664375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G010082F02AtanP5 : Rat := ((368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G010082F02AtanP6 : Rat := ((1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G010082F02AtanH6_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 6 0 = q11EdgeS004G010082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082F02AtanH5_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 5 1 = q11EdgeS004G010082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3259903314857924630025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH6)) = q11EdgeS004G010082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F02AtanDown ^ 2) 5 0 q11EdgeS004G010082F02AtanH6 q11EdgeS004G010082F02AtanH5 q11EdgeS004G010082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e42070db58e88be : q11EdgeS004G010082F02AtanH4 = N3.frac (3295206874106508908771759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanH4_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 4 2 = q11EdgeS004G010082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH4 = N3.frac (3295206874106508908771759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e42070db58e88be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3259903314857924630025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3259903314857924630025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH5) = N3.frac (-3259903314857924630025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3259903314857924630025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295206874106508908771759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH5)) = N3.frac (3295206874106508908771759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295206874106508908771759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295206874106508908771759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH5)) = q11EdgeS004G010082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F02AtanDown ^ 2) 4 1 q11EdgeS004G010082F02AtanH5 q11EdgeS004G010082F02AtanH4 q11EdgeS004G010082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e096f1d8e3dbc7cb : q11EdgeS004G010082F02AtanH3 = N3.frac (996427443366740534239145021415557695266708706871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanH3_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 3 3 = q11EdgeS004G010082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH3 = N3.frac (996427443366740534239145021415557695266708706871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e096f1d8e3dbc7cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F02AtanH4 = N3.frac (3295206874106508908771759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e42070db58e88be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3259903314857924630025 : Int) * (3295206874106508908771759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1193561756893603146555471582412411535249273775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH4) = N3.frac (-1193561756893603146555471582412411535249273775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1193561756893603146555471582412411535249273775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996427443366740534239145021415557695266708706871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH4)) = N3.frac (996427443366740534239145021415557695266708706871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996427443366740534239145021415557695266708706871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996427443366740534239145021415557695266708706871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH4)) = q11EdgeS004G010082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F02AtanDown ^ 2) 3 2 q11EdgeS004G010082F02AtanH4 q11EdgeS004G010082F02AtanH3 q11EdgeS004G010082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e99b3ff5d6bcdfd : q11EdgeS004G010082F02AtanH2 = N3.frac (2109496589183260424376697371395991505158299519104018257832378716678174293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanH2_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 2 4 = q11EdgeS004G010082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH2 = N3.frac (2109496589183260424376697371395991505158299519104018257832378716678174293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e99b3ff5d6bcdfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F02AtanH3 = N3.frac (996427443366740534239145021415557695266708706871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e096f1d8e3dbc7cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3259903314857924630025 : Int) * (996427443366740534239145021415557695266708706871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3248257125646644430641486837066466839328408864892160231535748850401775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH3) = N3.frac (-3248257125646644430641486837066466839328408864892160231535748850401775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3248257125646644430641486837066466839328408864892160231535748850401775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109496589183260424376697371395991505158299519104018257832378716678174293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH3)) = N3.frac (2109496589183260424376697371395991505158299519104018257832378716678174293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109496589183260424376697371395991505158299519104018257832378716678174293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109496589183260424376697371395991505158299519104018257832378716678174293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH3)) = q11EdgeS004G010082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F02AtanDown ^ 2) 2 3 q11EdgeS004G010082F02AtanH3 q11EdgeS004G010082F02AtanH2 q11EdgeS004G010082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_983640583faa1d02 : q11EdgeS004G010082F02AtanH1 = N3.frac (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanH1_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 1 5 = q11EdgeS004G010082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH1 = N3.frac (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_983640583faa1d02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F02AtanH2 = N3.frac (2109496589183260424376697371395991505158299519104018257832378716678174293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e99b3ff5d6bcdfd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3259903314857924630025 : Int) * (2109496589183260424376697371395991505158299519104018257832378716678174293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1375350984751999258312938052379096819513536945352554484681945623668787203638422795862898189465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH2) = N3.frac (-1375350984751999258312938052379096819513536945352554484681945623668787203638422795862898189465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1375350984751999258312938052379096819513536945352554484681945623668787203638422795862898189465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH2)) = N3.frac (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH2)) = q11EdgeS004G010082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F02AtanDown ^ 2) 1 4 q11EdgeS004G010082F02AtanH2 q11EdgeS004G010082F02AtanH1 q11EdgeS004G010082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75115022248dd536 : q11EdgeS004G010082F02AtanH0 = N3.frac (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanH0_exact : hsum (-q11EdgeS004G010082F02AtanDown ^ 2) 0 6 = q11EdgeS004G010082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge8 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (-3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F02AtanH0 = N3.frac (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75115022248dd536
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F02AtanH1 = N3.frac (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_983640583faa1d02
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3259903314857924630025 : Int) * (638338797693830237945438808401673306511804108779029302506587771731770665284043022049005370642997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-693640920868179775624609050935774720292483475802544026754619184243957610011868366816029466463493360406729732527394975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH1) = N3.frac (-693640920868179775624609050935774720292483475802544026754619184243957610011868366816029466463493360406729732527394975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-693640920868179775624609050935774720292483475802544026754619184243957610011868366816029466463493360406729732527394975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH1)) = N3.frac (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F02AtanDown ^ 2)) * q11EdgeS004G010082F02AtanH1)) = q11EdgeS004G010082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F02AtanDown ^ 2) 0 5 q11EdgeS004G010082F02AtanH1 q11EdgeS004G010082F02AtanH0 q11EdgeS004G010082F02AtanH1_exact hBridge33
theorem q11EdgeS004G010082F02AtanP0_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf435690678e92a9 : q11EdgeS004G010082F02AtanP1 = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanP1_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP1 = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf435690678e92a9
  have hBridge2 : q11EdgeS004G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge10 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3259903314857924630025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02AtanP0 * (q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3259903314857924630025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3259903314857924630025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F02AtanP0 * (q11EdgeS004G010082F02AtanDown ^ 2)) = q11EdgeS004G010082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02AtanDown ^ 2) 0 q11EdgeS004G010082F02AtanP0 q11EdgeS004G010082F02AtanP1 q11EdgeS004G010082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b212e3e765a03183 : q11EdgeS004G010082F02AtanP2 = N3.frac (10626969622221685285897477476503533131500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanP2_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP2 = N3.frac (10626969622221685285897477476503533131500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b212e3e765a03183
  have hBridge2 : q11EdgeS004G010082F02AtanP1 = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf435690678e92a9
  have hBridge3 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge10 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3259903314857924630025 : Int) * (3259903314857924630025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10626969622221685285897477476503533131500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02AtanP1 * (q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (10626969622221685285897477476503533131500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10626969622221685285897477476503533131500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10626969622221685285897477476503533131500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F02AtanP1 * (q11EdgeS004G010082F02AtanDown ^ 2)) = q11EdgeS004G010082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02AtanDown ^ 2) 1 q11EdgeS004G010082F02AtanP1 q11EdgeS004G010082F02AtanP2 q11EdgeS004G010082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b7f356caa21e48b : q11EdgeS004G010082F02AtanP3 = N3.frac (34642893498374938887593677657329804502197749523019253376181265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanP3_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP3 = N3.frac (34642893498374938887593677657329804502197749523019253376181265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b7f356caa21e48b
  have hBridge2 : q11EdgeS004G010082F02AtanP2 = N3.frac (10626969622221685285897477476503533131500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b212e3e765a03183
  have hBridge3 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge10 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10626969622221685285897477476503533131500625 : Int) * (3259903314857924630025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (34642893498374938887593677657329804502197749523019253376181265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02AtanP2 * (q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (34642893498374938887593677657329804502197749523019253376181265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34642893498374938887593677657329804502197749523019253376181265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (34642893498374938887593677657329804502197749523019253376181265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F02AtanP2 * (q11EdgeS004G010082F02AtanDown ^ 2)) = q11EdgeS004G010082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02AtanDown ^ 2) 2 q11EdgeS004G010082F02AtanP2 q11EdgeS004G010082F02AtanP3 q11EdgeS004G010082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f18cbd1d0803a760 : q11EdgeS004G010082F02AtanP4 = N3.frac (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanP4_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP4 = N3.frac (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f18cbd1d0803a760
  have hBridge2 : q11EdgeS004G010082F02AtanP3 = N3.frac (34642893498374938887593677657329804502197749523019253376181265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b7f356caa21e48b
  have hBridge3 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge10 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34642893498374938887593677657329804502197749523019253376181265625 : Int) * (3259903314857924630025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02AtanP3 * (q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F02AtanP3 * (q11EdgeS004G010082F02AtanDown ^ 2)) = q11EdgeS004G010082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02AtanDown ^ 2) 3 q11EdgeS004G010082F02AtanP3 q11EdgeS004G010082F02AtanP4 q11EdgeS004G010082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cee3f6d28e763ed3 : q11EdgeS004G010082F02AtanP5 = N3.frac (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanP5_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP5 = N3.frac (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cee3f6d28e763ed3
  have hBridge2 : q11EdgeS004G010082F02AtanP4 = N3.frac (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f18cbd1d0803a760
  have hBridge3 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge10 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112932483351622508481802900664447977054380345210385966925742909649363825708664375390625 : Int) * (3259903314857924630025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02AtanP4 * (q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F02AtanP4 * (q11EdgeS004G010082F02AtanDown ^ 2)) = q11EdgeS004G010082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02AtanDown ^ 2) 4 q11EdgeS004G010082F02AtanP4 q11EdgeS004G010082F02AtanP5 q11EdgeS004G010082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72d63d69683ab0ae : q11EdgeS004G010082F02AtanP6 = N3.frac (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanP6_exact : (q11EdgeS004G010082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G010082F02AtanP6 = N3.frac (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_72d63d69683ab0ae
  have hBridge2 : q11EdgeS004G010082F02AtanP5 = N3.frac (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cee3f6d28e763ed3
  have hBridge3 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57095563005 : Int) * (-57095563005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3259903314857924630025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F02AtanDown ^ 2) = (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanDown) := pow_two q11EdgeS004G010082F02AtanDown
  have hBridge10 : (q11EdgeS004G010082F02AtanDown ^ 2) = N3.frac (3259903314857924630025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368148976833091601674067597143559940377688802953040187770575864540183585828590858497362949725149667978515625 : Int) * (3259903314857924630025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F02AtanP5 * (q11EdgeS004G010082F02AtanDown ^ 2)) = N3.frac (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F02AtanP5 * (q11EdgeS004G010082F02AtanDown ^ 2)) = q11EdgeS004G010082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F02AtanDown ^ 2) 5 q11EdgeS004G010082F02AtanP5 q11EdgeS004G010082F02AtanP6 q11EdgeS004G010082F02AtanP5_exact hBridge19
def q11EdgeS004G010082F02AtanSeries : QI := ⟨((-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685 : Rat) / (77 * 2 ^ 507)), ((-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979 : Rat) / (77 * 2 ^ 507))⟩
def q11EdgeS004G010082F02AtanShifted : QI := ⟨((2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791 : Rat) / (36716461181640625 * 2 ^ 507)), ((2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G010082F02AtanPositive : QI := ⟨((21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743 : Rat) / (36716461181640625 * 2 ^ 507)), ((21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G010082F02AtanValue : QI := ⟨((785767570339 : Rat) / 549755813888), ((196441892585 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6a2a1d02cc38c4b9 : q11EdgeS004G010082F02AtanSeries.lo = N3.frac (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685) (((77 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c798751b02fd33a : q11EdgeS004G010082F02AtanSeries.hi = N3.frac (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979) (((77 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanSeries_exact : atser q11EdgeS004G010082F02AtanRatio = q11EdgeS004G010082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082F02AtanRatio q11EdgeS004G010082F02AtanDown q11EdgeS004G010082F02AtanUp q11EdgeS004G010082F02AtanH0 q11EdgeS004G010082F02AtanP6 q11EdgeS004G010082F02AtanSeries
    q11EdgeS004G010082F02AtanDown_exact q11EdgeS004G010082F02AtanUp_exact q11EdgeS004G010082F02AtanH0_exact q11EdgeS004G010082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F02AtanDown = N3.frac (-57095563005) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G010082F02AtanUp = N3.frac (-114191126009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082F02AtanH0 = N3.frac (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75115022248dd536
  have hBridge7 : q11EdgeS004G010082F02AtanP6 = N3.frac (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_72d63d69683ab0ae
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57095563005 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57095563004 rfl
  have hBridge11 : q11EdgeS004G010082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-57095563005 : Int) * (193479445614963813782486500562571954111140471649051177152894570711878959279926385526233474637609370917488333003704594273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-11046817877281637400613045358432294950798589571443817733602508480202512821500866376574983431511695379797869773365436560722033670365 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanH0) = N3.frac (-11046817877281637400613045358432294950798589571443817733602508480202512821500866376574983431511695379797869773365436560722033670365) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082F02AtanDown) = N3.frac (57095563005) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57095563005) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57095563005 : Int) * (1200130069939748611906473316331467097311099549067248419526554663044987385777858295183230185413278027870254471076500857226806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (68522102022439973424967340399954575118610350389596171119065074034461622434109949226596007070681647603848260118731304868729648124757080078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) = N3.frac (68522102022439973424967340399954575118610350389596171119065074034461622434109949226596007070681647603848260118731304868729648124757080078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68522102022439973424967340399954575118610350389596171119065074034461622434109949226596007070681647603848260118731304868729648124757080078125 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5270930924803074878843641569227275009123873106892013163005005694958586341085380709738154390052434431065250778363946528363819086519775390625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) / (13 : Rat)) = N3.frac (5270930924803074878843641569227275009123873106892013163005005694958586341085380709738154390052434431065250778363946528363819086519775390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt33 : ((-11046817877281637400613045358432294950798589571443817733602508480202512821500866376574983431511695379797869773365436560722033670365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (5270930924803074878843641569227275009123873106892013163005005694958586341085380709738154390052434431065250778363946528363819086519775390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanH0) - (((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) / (13 : Rat))) = N3.frac (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt38 : ((-11046817877281637400613045358432294950798589571443817733602508480202512821500866376574983431511695379797869773365436560722033670365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (5270930924803074878843641569227275009123873106892013163005005694958586341085380709738154390052434431065250778363946528363819086519775390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (-3338695839106154524128840359294441905783380225142439570250471528760908455049059821409099149536989555866613505693092666377749412325735631194355746723340435 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanH0) + (((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) / (13 : Rat))) = N3.frac (-3338695839106154524128840359294441905783380225142439570250471528760908455049059821409099149536989555866613505693092666377749412325735631194355746723340435) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-114191126009 : Int) * 549755813888 - (-57095563005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G010082F02AtanUp - q11EdgeS004G010082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt48 : ((-3338695839106154524128840359294441905783380225142439570250471528760908455049059821409099149536989555866613505693092666377749412325735631194355746723340435 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 507 : Nat) : Int)) * (((77 * 2 ^ 507 : Nat) : Int) : Int) = (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979 : Int) * ((77 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanH0) + (((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F02AtanUp - q11EdgeS004G010082F02AtanDown)) = N3.frac (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979) (((77 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082F02AtanSeries.lo = N3.frac (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a2a1d02cc38c4b9
  have hBridge53 : q11EdgeS004G010082F02AtanSeries.hi = N3.frac (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c798751b02fd33a
  have hInt54 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt56 : (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685 : Int) * ((77 * 2 ^ 507 : Nat) : Int) = (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685 : Int) * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanH0) - (((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) / (13 : Rat))) = q11EdgeS004G010082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt60 : (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979 : Int) * ((77 * 2 ^ 507 : Nat) : Int) = (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979 : Int) * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082F02AtanDown * q11EdgeS004G010082F02AtanH0) + (((-q11EdgeS004G010082F02AtanDown) * q11EdgeS004G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F02AtanUp - q11EdgeS004G010082F02AtanDown)) = q11EdgeS004G010082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_83cebe3fced7434e : q11EdgeS004G010082F02AtanShifted.lo = N3.frac (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e285c8147ba5dee7 : q11EdgeS004G010082F02AtanShifted.hi = N3.frac (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanShifted_exact : atanS q11EdgeS004G010082F02AtanReduced = q11EdgeS004G010082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082F02AtanReduced q11EdgeS004G010082F02AtanRatio q11EdgeS004G010082F02AtanIndex q11EdgeS004G010082F02AtanSeries q11EdgeS004G010082F02AtanShifted
    q11EdgeS004G010082F02AtanIndex_exact q11EdgeS004G010082F02AtanRatio_exact q11EdgeS004G010082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082F02AtanSeries.lo = N3.frac (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a2a1d02cc38c4b9
  have hBridge9 : q11EdgeS004G010082F02AtanSeries.hi = N3.frac (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979) (((77 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c798751b02fd33a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((77 * 2 ^ 507 : Nat) : Int) + (-3338695839106966247491260032825783826585041225493844646708932898788011225926083443705626298166289231642681580595476714997617460091103659333679792133496685 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791 : Int) * 1000000000000000000000 * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082F02AtanSeries.lo) = N3.frac (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((77 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((77 * 2 ^ 507 : Nat) : Int) + (-3338695839076811916905411233096152966977951293801785022278645017699366086165862357555446567414276717739673944929017144686300644019711523024518686424440979 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697 : Int) * 1000000000000000000000 * ((77 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082F02AtanSeries.hi) = N3.frac (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082F02AtanShifted.lo = N3.frac (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83cebe3fced7434e
  have hBridge21 : q11EdgeS004G010082F02AtanShifted.hi = N3.frac (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e285c8147ba5dee7
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082F02AtanSeries.lo) = q11EdgeS004G010082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082F02AtanSeries.hi) = q11EdgeS004G010082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_86cf1213c490a6df : q11EdgeS004G010082F02AtanPositive.lo = N3.frac (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33419ffec84064f2 : q11EdgeS004G010082F02AtanPositive.hi = N3.frac (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F02AtanPositive_exact : atanP q11EdgeS004G010082F02AtanMagnitude = q11EdgeS004G010082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082F02AtanMagnitude q11EdgeS004G010082F02AtanReduced q11EdgeS004G010082F02AtanShifted q11EdgeS004G010082F02AtanPositive
    q11EdgeS004G010082F02AtanReduced_exact q11EdgeS004G010082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F02AtanMagnitude = N3.frac (402131782359236793229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (402131782359236793229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344849992865486793228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082F02AtanShifted.lo = N3.frac (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83cebe3fced7434e
  have hBridge24 : q11EdgeS004G010082F02AtanShifted.hi = N3.frac (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e285c8147ba5dee7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2176731847737031102690387012837448550931654453547028666924223656476821127310198172695777231519451320556163030467557971037912691939429061754928255210862255328762434447697 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F02AtanShifted.hi) = N3.frac (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (2176731847722652397355545344044495246569934403214041234959930019630161451287422653516389795536393602885309102985721750746262351673718898433960201264325142678908150191791 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F02AtanShifted.lo) = N3.frac (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082F02AtanPositive.lo = N3.frac (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86cf1213c490a6df
  have hBridge46 : q11EdgeS004G010082F02AtanPositive.hi = N3.frac (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33419ffec84064f2
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F02AtanShifted.hi) = q11EdgeS004G010082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F02AtanShifted.lo) = q11EdgeS004G010082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082F02AtanValue_exact : atanI q11EdgeS004G010082F02AtanArgument = q11EdgeS004G010082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082F02AtanArgument q11EdgeS004G010082F02AtanMagnitude q11EdgeS004G010082F02AtanPositive q11EdgeS004G010082F02AtanValue
    q11EdgeS004G010082F02AtanMagnitude_exact q11EdgeS004G010082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F02AtanArgument = N3.frac (402131782359236793229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (402131782359236793229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402131782359236793229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F02AtanPositive.lo = N3.frac (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86cf1213c490a6df
  have hBridge10 : q11EdgeS004G010082F02AtanPositive.hi = N3.frac (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33419ffec84064f2
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1571535140678 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3353153539587544896968227562533483174677067914345482895082738216938954269381270828985402896030577196749247505360197911824223591443279619310595683915628649248127417581568 rfl
  have hInt13 : (21988362489098256325917227491061913821499060538285660466822878296932610165033282284169171214848787185518845343344972384207802551887915622455541592356302441669231146669743 : Int) * 1099511627776 < ((1571535140678 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12030823316369664819280283585887240380052023732707494936351187280094877659522534146967465579866311237126379611206093925804544032704253050678802303412371350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS004G010082F02AtanPositive.lo) = N3.frac (1571535140678) 1099511627776 := root129_rdn_cert (1571535140678 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1571535140680 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3778730476227860735301176899802550709470402852062497720724127455747620900015145356786442896323664733299143752421983717513758167977484788329708356394905489213279923339263 rfl
  have hInt17 : (21988362489112635031328989044134653174442023144360751516560817392014534730213227430833727810476363928069463613206293046668831027736457244964653484423577217669032420862289 : Int) * 1099511627776 ≤ (1571535140680 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11605246379729348980947334248618172845258688794990480110709798041286211028888659619166425579573223700576483364144308120115009456170047881659689630933094510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS004G010082F02AtanPositive.hi) = N3.frac (1571535140680) 1099511627776 := root129_rup_cert (1571535140680 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082F02AtanValue.lo = N3.frac (785767570339) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082F02AtanValue.hi = N3.frac (196441892585) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1571535140678 : Int) * 549755813888 = (785767570339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082F02AtanPositive.lo) = q11EdgeS004G010082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1571535140680 : Int) * 137438953472 = (196441892585 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082F02AtanPositive.hi) = q11EdgeS004G010082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082F02 : EV := ⟨⟨((1936573200157 : Rat) / 549755813888), ((3873146402527 : Rat) / 1099511627776)⟩, ⟨((1705255365123 : Rat) / 1099511627776), ((3410510731193 : Rat) / 2199023255552)⟩, ⟨((785767570339 : Rat) / 549755813888), ((196441892585 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G010082F02AtU_exact : edge q11EdgeS004G010082F02U q11EdgeS004G010082Y = q11EdgeS004G010082F02 := by
  refine q11Edge082_exact q11EdgeS004G010082F02U q11EdgeS004G010082Y q11EdgeS004G010082F02LogArgument q11EdgeS004G010082F02AtanArgument q11EdgeS004G010082F02LogValue q11EdgeS004G010082F02AtanValue q11EdgeS004G010082F02
    q11EdgeS004G010082F02LogArgument_exact q11EdgeS004G010082F02AtanArgument_exact q11EdgeS004G010082F02LogValue_exact q11EdgeS004G010082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F02U = N3.frac (402131782359236793229) (86133886866642605000) := rfl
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
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (402131782359236793229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402131782359236793229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082F02LogValue.lo = N3.frac (1705255365123) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G010082F02LogValue.hi = N3.frac (3410510731193) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1705255365123 : Int) * (1099511627776 : Int) = (1705255365123 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) = N3.frac (1705255365123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3410510731193 : Int) * (2199023255552 : Int) = (3410510731193 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) = N3.frac (3410510731193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082F02AtanValue.lo = N3.frac (785767570339) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082F02AtanValue.hi = N3.frac (196441892585) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1705255365123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (605743737347 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) - (1 : Rat)) = N3.frac (605743737347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (402131782359236793229 : Int) * (605743737347 : Int) * (94705210155416038859582996480000 : Int) = (243588808752294500077085924023463 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) - (1 : Rat))) = N3.frac (243588808752294500077085924023463) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (785767570339 : Int) * (591907563471350242872393728 : Int) = (562627156939674929073515625 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.lo) = N3.frac (562627156939674929073515625) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((243588808752294500077085924023463 : Int) * 591907563471350242872393728 + (562627156939674929073515625 : Int) * 94705210155416038859582996480000) * (94705210155416038859582996480000 : Int) = (333609153862642488728848424023463 : Int) * 94705210155416038859582996480000 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.lo)) = N3.frac (333609153862642488728848424023463) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3410510731193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1211487475641 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) - (1 : Rat)) = N3.frac (1211487475641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (402131782359236793229 : Int) * (1211487475641 : Int) * (189410420310832077719165992960000 : Int) = (487177617885407798048369091234789 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) - (1 : Rat))) = N3.frac (487177617885407798048369091234789) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (147976890867837560718098432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (196441892585 : Int) * (147976890867837560718098432 : Int) = (140656789235097737860546875 : Int) * 17226777373328521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.hi) = N3.frac (140656789235097737860546875) (147976890867837560718098432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (147976890867837560718098432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((487177617885407798048369091234789 : Int) * 147976890867837560718098432 + (140656789235097737860546875 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (667218308106332902509869091234789 : Int) * 189410420310832077719165992960000 * 147976890867837560718098432 := rfl
  have hBridge77 : ((q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.hi)) = N3.frac (667218308106332902509869091234789) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94705210155416038859582996480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3873146400314 : Int) * 94705210155416038859582996480000 ≤ (333609153862642488728848424023463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57573298941239268376333451788288 rfl
  have hInt80 : (333609153862642488728848424023463 : Int) * 1099511627776 < ((3873146400314 : Int)+1) * 94705210155416038859582996480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37131911214176770483249544691711 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.lo))) = N3.frac (3873146400314) 1099511627776 := root129_rdn_cert (3873146400314 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3873146402527 : Int)-1) * 189410420310832077719165992960000 < (667218308106332902509869091234789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105921205103075454170064972939263 rfl
  have hInt84 : (667218308106332902509869091234789 : Int) * 1099511627776 ≤ (3873146402527 : Int) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83489215207756623549101020020736 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.hi))) = N3.frac (3873146402527) 1099511627776 := root129_rup_cert (3873146402527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082F02.g.lo = N3.frac (1936573200157) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3873146400314 : Int) * 549755813888 = (1936573200157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.lo))) = q11EdgeS004G010082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082F02.g.hi = N3.frac (3873146402527) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3873146402527 : Int) * 1099511627776 = (3873146402527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F02AtanValue.hi))) = q11EdgeS004G010082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082F02.l.lo = N3.frac (1705255365123) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1705255365123 : Int) * 1099511627776 = (1705255365123 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.lo) = q11EdgeS004G010082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082F02.l.hi = N3.frac (3410510731193) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3410510731193 : Int) * 2199023255552 = (3410510731193 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F02LogValue.hi) = q11EdgeS004G010082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082F02.a.lo = N3.frac (785767570339) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (785767570339 : Int) * 549755813888 = (785767570339 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082F02AtanValue.lo = q11EdgeS004G010082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082F02.a.hi = N3.frac (196441892585) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (196441892585 : Int) * 137438953472 = (196441892585 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G010082F02AtanValue.hi = q11EdgeS004G010082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082F02_exact : edge (q11EdgeS004G010082X + frequencyEdge 2) q11EdgeS004G010082Y = q11EdgeS004G010082F02 := by
  rw [q11EdgeS004G010082F02U_exact]
  exact q11EdgeS004G010082F02AtU_exact

end Li2Lean.P0.Q11Data
end
