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
def q11EdgeS004G010082F01U : Rat := ((315997895492594188229 : Rat) / 86133886866642605000)
def q11EdgeS004G010082F01LogArgument : Rat := ((103135873363354766263133652686987482156441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082F01AtanArgument : Rat := ((315997895492594188229 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082F01U_exact : q11EdgeS004G010082X + frequencyEdge 1 = q11EdgeS004G010082F01U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 2 + (3 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (315997895492594188229 : Int) * 86133886866642605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G010082X + frequencyEdge 1) = N3.frac (315997895492594188229) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082F01U = N3.frac (315997895492594188229) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315997895492594188229 : Int) * 86133886866642605000 = (315997895492594188229 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X + frequencyEdge 1) = q11EdgeS004G010082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082F01LogArgument_exact : q11EdgeS004G010082F01U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082F01LogArgument := by
  have hBridge1 : q11EdgeS004G010082F01U = N3.frac (315997895492594188229) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315997895492594188229 : Int) * (315997895492594188229 : Int) * (7419046466755587434695464801186025000000 : Int) = (99854669955748478381844590186987482156441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082F01U * q11EdgeS004G010082F01U) = N3.frac (99854669955748478381844590186987482156441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01U ^ 2) = (q11EdgeS004G010082F01U * q11EdgeS004G010082F01U) := pow_two q11EdgeS004G010082F01U
  have hBridge8 : (q11EdgeS004G010082F01U ^ 2) = N3.frac (99854669955748478381844590186987482156441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((99854669955748478381844590186987482156441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (103135873363354766263133652686987482156441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082F01U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (103135873363354766263133652686987482156441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082F01LogArgument = N3.frac (103135873363354766263133652686987482156441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103135873363354766263133652686987482156441 : Int) * 7419046466755587434695464801186025000000 = (103135873363354766263133652686987482156441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082F01U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082F01AtanArgument_exact : q11EdgeS004G010082F01U / q11EdgeS004G010082Y = q11EdgeS004G010082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G010082F01U = N3.frac (315997895492594188229) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (315997895492594188229 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (315997895492594188229 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082F01U / q11EdgeS004G010082Y) = N3.frac (315997895492594188229) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082F01AtanArgument = N3.frac (315997895492594188229) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (315997895492594188229 : Int) * 57281789493750000000 = (315997895492594188229 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082F01U / q11EdgeS004G010082Y) = q11EdgeS004G010082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082F01LogK : Int := 4
def q11EdgeS004G010082F01LogDown : Rat := ((955303795709 : Rat) / 1099511627776)
def q11EdgeS004G010082F01LogUp : Rat := ((477651897855 : Rat) / 549755813888)
def q11EdgeS004G010082F01LogY : Rat := ((-144207832067 : Rat) / 2054815423485)
theorem q11EdgeS004G010082F01LogK_exact : logRed q11EdgeS004G010082F01LogArgument = q11EdgeS004G010082F01LogK := by
  have hBridge1 : q11EdgeS004G010082F01LogArgument = N3.frac (103135873363354766263133652686987482156441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3212159320366914809269294073943256893161 : Int) * 103135873363354766263133652686987482156441 + (-44653832318313716248366143522140277874729 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082F01LogArgument.num = (103135873363354766263133652686987482156441 : Int) ∧ q11EdgeS004G010082F01LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (3212159320366914809269294073943256893161) (-44653832318313716248366143522140277874729) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 103135873363354766263133652686987482156441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (103135873363354766263133652686987482156441 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 103135873363354766263133652686987482156441 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (103135873363354766263133652686987482156441 : Int) * 1 * (118704743468089398955127436818976400000000 : Int) = (103135873363354766263133652686987482156441 : Int) * 7419046466755587434695464801186025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082F01LogArgument / pow2z (4 : Int)) = N3.frac (103135873363354766263133652686987482156441) (118704743468089398955127436818976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (118704743468089398955127436818976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118704743468089398955127436818976399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (103135873363354766263133652686987482156441 : Int) * 3 ≤ (4 : Int) * 118704743468089398955127436818976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165411353782293297031108789214943153530677 rfl
  have hBridge42 : (q11EdgeS004G010082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (118704743468089398955127436818976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118704743468089398955127436818976399999999 rfl
  have hInt45 : (2 : Int) * 118704743468089398955127436818976400000000 ≤ (103135873363354766263133652686987482156441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71998133153885500879146084423009646469323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G010082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 103135873363354766263133652686987482156441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G010082F01LogDown_exact : rdn (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK) = q11EdgeS004G010082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogArgument = N3.frac (103135873363354766263133652686987482156441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (118704743468089398955127436818976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103135873363354766263133652686987482156441 : Int) * 1 * (118704743468089398955127436818976400000000 : Int) = (103135873363354766263133652686987482156441 : Int) * 7419046466755587434695464801186025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK) = N3.frac (103135873363354766263133652686987482156441) (118704743468089398955127436818976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (118704743468089398955127436818976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (955303795709 : Int) * 118704743468089398955127436818976400000000 ≤ (103135873363354766263133652686987482156441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112671622168432243538007079471930992905216 rfl
  have hInt18 : (103135873363354766263133652686987482156441 : Int) * 1099511627776 < ((955303795709 : Int)+1) * 118704743468089398955127436818976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6033121299657155417120357347045407094783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK)) = N3.frac (955303795709) 1099511627776 := root129_rdn_cert (955303795709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F01LogDown = N3.frac (955303795709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (955303795709 : Int) * 1099511627776 = (955303795709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK)) = q11EdgeS004G010082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F01LogUp_exact : rup (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK) = q11EdgeS004G010082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogArgument = N3.frac (103135873363354766263133652686987482156441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (118704743468089398955127436818976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103135873363354766263133652686987482156441 : Int) * 1 * (118704743468089398955127436818976400000000 : Int) = (103135873363354766263133652686987482156441 : Int) * 7419046466755587434695464801186025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK) = N3.frac (103135873363354766263133652686987482156441) (118704743468089398955127436818976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (118704743468089398955127436818976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((955303795710 : Int)-1) * 118704743468089398955127436818976400000000 < (103135873363354766263133652686987482156441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112671622168432243538007079471930992905215 rfl
  have hInt18 : (103135873363354766263133652686987482156441 : Int) * 1099511627776 ≤ (955303795710 : Int) * 118704743468089398955127436818976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6033121299657155417120357347045407094784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK)) = N3.frac (955303795710) 1099511627776 := root129_rup_cert (955303795710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082F01LogUp = N3.frac (477651897855) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (955303795710 : Int) * 549755813888 = (477651897855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082F01LogArgument / pow2z q11EdgeS004G010082F01LogK)) = q11EdgeS004G010082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082F01LogY_exact : logCoordinate q11EdgeS004G010082F01LogDown = q11EdgeS004G010082F01LogY := by
  have hBridge1 : q11EdgeS004G010082F01LogDown = N3.frac (955303795709) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((955303795709 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-144207832067 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082F01LogDown - (1 : Rat)) = N3.frac (-144207832067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((955303795709 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2054815423485 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082F01LogDown + (1 : Rat)) = N3.frac (2054815423485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-144207832067 : Int) * 1099511627776 * (2054815423485 : Int) = (-144207832067 : Int) * 1099511627776 * (2054815423485 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082F01LogDown - (1 : Rat)) / (q11EdgeS004G010082F01LogDown + (1 : Rat))) = N3.frac (-144207832067) (2054815423485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082F01LogDown = ((q11EdgeS004G010082F01LogDown - (1 : Rat)) / (q11EdgeS004G010082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082F01LogDown = N3.frac (-144207832067) (2054815423485) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt23 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-144207832067 : Int) * 2054815423485 = (-144207832067 : Int) * 2054815423485 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082F01LogDown = q11EdgeS004G010082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082F01LogH0 : Rat := ((34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356 : Rat) / 34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375)
def q11EdgeS004G010082F01LogH1 : Rat := ((2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229 : Rat) / 8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375)
def q11EdgeS004G010082F01LogH2 : Rat := ((387763939403376982870670547246977158193534899949935111677001407557783909536 : Rat) / 1931996662214082910654243059284797720674913048612328443317870065016020484375)
def q11EdgeS004G010082F01LogH3 : Rat := ((65619042088577410331375611748101438486406184006349 : Rat) / 457573366512712685218871547888631072625271221049375)
def q11EdgeS004G010082F01LogH4 : Rat := ((1727114583702793164682588 : Rat) / 15481643556836746261665825)
def q11EdgeS004G010082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F01LogP1 : Rat := ((20795898829464073492489 : Rat) / 4222266424591839889545225)
def q11EdgeS004G010082F01LogP2 : Rat := ((432469408125305222039259234997192937939415121 : Rat) / 17827533760235559164371618748907704128257320300625)
def q11EdgeS004G010082F01LogP3 : Rat := ((8993590058212055540897177225636429084236946290569704315292446526169 : Rat) / 75272597229120113402113365946160950156165443452428380908488444091533265625)
def q11EdgeS004G010082F01LogP4 : Rat := ((187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641 : Rat) / 317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625)
def q11EdgeS004G010082F01LogP5 : Rat := ((3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449 : Rat) / 1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625)
def q11EdgeS004G010082F01LogP6 : Rat := ((80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561 : Rat) / 5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625)
theorem q11EdgeS004G010082F01LogH6_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 6 0 = q11EdgeS004G010082F01LogH6 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082F01LogH5_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 5 1 = q11EdgeS004G010082F01LogH5 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20795898829464073492489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4222266424591839889545225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH6)) = q11EdgeS004G010082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 5 0 q11EdgeS004G010082F01LogH6 q11EdgeS004G010082F01LogH5 q11EdgeS004G010082F01LogH6_exact hBridge32
theorem q11EdgeS004G010082F01LogH4_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 4 2 = q11EdgeS004G010082F01LogH4 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH4 = N3.frac (1727114583702793164682588) (15481643556836746261665825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46444930670510238784997475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20795898829464073492489 : Int) * (1 : Int) * (46444930670510238784997475 : Int) = (20795898829464073492489 : Int) * 4222266424591839889545225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH5) = N3.frac (20795898829464073492489) (46444930670510238784997475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46444930670510238784997475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15481643556836746261665825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46444930670510238784997475 + (20795898829464073492489 : Int) * 9) * (15481643556836746261665825 : Int) = (1727114583702793164682588 : Int) * 9 * 46444930670510238784997475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH5)) = N3.frac (1727114583702793164682588) (15481643556836746261665825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15481643556836746261665825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15481643556836746261665825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1727114583702793164682588 : Int) * 15481643556836746261665825 = (1727114583702793164682588 : Int) * 15481643556836746261665825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH5)) = q11EdgeS004G010082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 4 1 q11EdgeS004G010082F01LogH5 q11EdgeS004G010082F01LogH4 q11EdgeS004G010082F01LogH5_exact hBridge32
theorem q11EdgeS004G010082F01LogH3_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 3 3 = q11EdgeS004G010082F01LogH3 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH3 = N3.frac (65619042088577410331375611748101438486406184006349) (457573366512712685218871547888631072625271221049375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F01LogH4 = N3.frac (1727114583702793164682588) (15481643556836746261665825) := rfl
  have hInt19 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15481643556836746261665825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65367623787530383602695935412661581803610174435625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20795898829464073492489 : Int) * (1727114583702793164682588 : Int) * (65367623787530383602695935412661581803610174435625 : Int) = (35916900149575246954239476491408097542287081532 : Int) * 4222266424591839889545225 * 15481643556836746261665825 := rfl
  have hBridge23 : ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH4) = N3.frac (35916900149575246954239476491408097542287081532) (65367623787530383602695935412661581803610174435625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65367623787530383602695935412661581803610174435625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457573366512712685218871547888631072625271221049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65367623787530383602695935412661581803610174435625 + (35916900149575246954239476491408097542287081532 : Int) * 7) * (457573366512712685218871547888631072625271221049375 : Int) = (65619042088577410331375611748101438486406184006349 : Int) * 7 * 65367623787530383602695935412661581803610174435625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH4)) = N3.frac (65619042088577410331375611748101438486406184006349) (457573366512712685218871547888631072625271221049375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457573366512712685218871547888631072625271221049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457573366512712685218871547888631072625271221049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65619042088577410331375611748101438486406184006349 : Int) * 457573366512712685218871547888631072625271221049375 = (65619042088577410331375611748101438486406184006349 : Int) * 457573366512712685218871547888631072625271221049375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH4)) = q11EdgeS004G010082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 3 2 q11EdgeS004G010082F01LogH4 q11EdgeS004G010082F01LogH3 q11EdgeS004G010082F01LogH4_exact hBridge32
theorem q11EdgeS004G010082F01LogH2_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 2 4 = q11EdgeS004G010082F01LogH2 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH2 = N3.frac (387763939403376982870670547246977158193534899949935111677001407557783909536) (1931996662214082910654243059284797720674913048612328443317870065016020484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F01LogH3 = N3.frac (65619042088577410331375611748101438486406184006349) (457573366512712685218871547888631072625271221049375) := rfl
  have hInt19 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457573366512712685218871547888631072625271221049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20795898829464073492489 : Int) * (65619042088577410331375611748101438486406184006349 : Int) * (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) = (1364606960560400739821935390017614058552290227469423013427394554579812661 : Int) * 4222266424591839889545225 * 457573366512712685218871547888631072625271221049375 := rfl
  have hBridge23 : ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH3) = N3.frac (1364606960560400739821935390017614058552290227469423013427394554579812661) (1931996662214082910654243059284797720674913048612328443317870065016020484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1931996662214082910654243059284797720674913048612328443317870065016020484375 + (1364606960560400739821935390017614058552290227469423013427394554579812661 : Int) * 5) * (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) = (387763939403376982870670547246977158193534899949935111677001407557783909536 : Int) * 5 * 1931996662214082910654243059284797720674913048612328443317870065016020484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH3)) = N3.frac (387763939403376982870670547246977158193534899949935111677001407557783909536) (1931996662214082910654243059284797720674913048612328443317870065016020484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387763939403376982870670547246977158193534899949935111677001407557783909536 : Int) * 1931996662214082910654243059284797720674913048612328443317870065016020484375 = (387763939403376982870670547246977158193534899949935111677001407557783909536 : Int) * 1931996662214082910654243059284797720674913048612328443317870065016020484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH3)) = q11EdgeS004G010082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 2 3 q11EdgeS004G010082F01LogH3 q11EdgeS004G010082F01LogH2 q11EdgeS004G010082F01LogH3_exact hBridge32
theorem q11EdgeS004G010082F01LogH1_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 1 5 = q11EdgeS004G010082F01LogH1 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH1 = N3.frac (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229) (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F01LogH2 = N3.frac (387763939403376982870670547246977158193534899949935111677001407557783909536) (1931996662214082910654243059284797720674913048612328443317870065016020484375) := rfl
  have hInt19 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1931996662214082910654243059284797720674913048612328443317870065016020484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20795898829464073492489 : Int) * (387763939403376982870670547246977158193534899949935111677001407557783909536 : Int) * (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) = (8063899653547065322345948811339669067732893755090369730750013376187144443059053992319539951475104 : Int) * 4222266424591839889545225 * 1931996662214082910654243059284797720674913048612328443317870065016020484375 := rfl
  have hBridge23 : ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH2) = N3.frac (8063899653547065322345948811339669067732893755090369730750013376187144443059053992319539951475104) (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 + (8063899653547065322345948811339669067732893755090369730750013376187144443059053992319539951475104 : Int) * 3) * (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) = (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229 : Int) * 3 * 8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH2)) = N3.frac (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229) (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229 : Int) * 8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 = (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229 : Int) * 8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH2)) = q11EdgeS004G010082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 1 4 q11EdgeS004G010082F01LogH2 q11EdgeS004G010082F01LogH1 q11EdgeS004G010082F01LogH2_exact hBridge32
theorem q11EdgeS004G010082F01LogH0_exact : hsum (q11EdgeS004G010082F01LogY ^ 2) 0 6 = q11EdgeS004G010082F01LogH0 := by
  have hBridge1 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt2 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge6 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge8 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082F01LogH0 = N3.frac (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356) (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082F01LogH1 = N3.frac (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229) (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375) := rfl
  have hInt19 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20795898829464073492489 : Int) * (2727198779416888553580388797673779787129403146643610889634610503898283177701815446623181540940928229 : Int) * (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) = (56714549904591522636501644552878613633923186753469420070129011539640093095914863181092331514458012134887277143473519571981 : Int) * 4222266424591839889545225 * 8157404639290024464774128546587320354185010758665561559711581471566288099776269177892586002968359375 := rfl
  have hBridge23 : ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH1) = N3.frac (56714549904591522636501644552878613633923186753469420070129011539640093095914863181092331514458012134887277143473519571981) (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 + (56714549904591522636501644552878613633923186753469420070129011539640093095914863181092331514458012134887277143473519571981 : Int) * 1) * (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) = (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356 : Int) * 1 * 34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH1)) = N3.frac (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356) (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356 : Int) * 34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 = (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356 : Int) * 34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082F01LogY ^ 2) * q11EdgeS004G010082F01LogH1)) = q11EdgeS004G010082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 0 5 q11EdgeS004G010082F01LogH1 q11EdgeS004G010082F01LogH0 q11EdgeS004G010082F01LogH1_exact hBridge32
theorem q11EdgeS004G010082F01LogP0_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F01LogP0 := by
  have hBridge1 : q11EdgeS004G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082F01LogP1_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F01LogP1 := by
  have hBridge1 : q11EdgeS004G010082F01LogP1 = N3.frac (20795898829464073492489) (4222266424591839889545225) := rfl
  have hBridge2 : q11EdgeS004G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt4 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge8 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge10 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20795898829464073492489 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 1 * 4222266424591839889545225 := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogP0 * (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20795898829464073492489 : Int) * 4222266424591839889545225 = (20795898829464073492489 : Int) * 4222266424591839889545225 := rfl
  have hBridge19 : (q11EdgeS004G010082F01LogP0 * (q11EdgeS004G010082F01LogY ^ 2)) = q11EdgeS004G010082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 0 q11EdgeS004G010082F01LogP0 q11EdgeS004G010082F01LogP1 q11EdgeS004G010082F01LogP0_exact hBridge19
theorem q11EdgeS004G010082F01LogP2_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F01LogP2 := by
  have hBridge1 : q11EdgeS004G010082F01LogP2 = N3.frac (432469408125305222039259234997192937939415121) (17827533760235559164371618748907704128257320300625) := rfl
  have hBridge2 : q11EdgeS004G010082F01LogP1 = N3.frac (20795898829464073492489) (4222266424591839889545225) := rfl
  have hBridge3 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt4 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge8 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge10 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge9.trans hBridge8
  have hInt11 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17827533760235559164371618748907704128257320300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20795898829464073492489 : Int) * (20795898829464073492489 : Int) * (17827533760235559164371618748907704128257320300625 : Int) = (432469408125305222039259234997192937939415121 : Int) * 4222266424591839889545225 * 4222266424591839889545225 := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogP1 * (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (432469408125305222039259234997192937939415121) (17827533760235559164371618748907704128257320300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17827533760235559164371618748907704128257320300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17827533760235559164371618748907704128257320300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (432469408125305222039259234997192937939415121 : Int) * 17827533760235559164371618748907704128257320300625 = (432469408125305222039259234997192937939415121 : Int) * 17827533760235559164371618748907704128257320300625 := rfl
  have hBridge19 : (q11EdgeS004G010082F01LogP1 * (q11EdgeS004G010082F01LogY ^ 2)) = q11EdgeS004G010082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 1 q11EdgeS004G010082F01LogP1 q11EdgeS004G010082F01LogP2 q11EdgeS004G010082F01LogP1_exact hBridge19
theorem q11EdgeS004G010082F01LogP3_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F01LogP3 := by
  have hBridge1 : q11EdgeS004G010082F01LogP3 = N3.frac (8993590058212055540897177225636429084236946290569704315292446526169) (75272597229120113402113365946160950156165443452428380908488444091533265625) := rfl
  have hBridge2 : q11EdgeS004G010082F01LogP2 = N3.frac (432469408125305222039259234997192937939415121) (17827533760235559164371618748907704128257320300625) := rfl
  have hBridge3 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt4 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge8 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge10 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge9.trans hBridge8
  have hInt11 : (17827533760235559164371618748907704128257320300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75272597229120113402113365946160950156165443452428380908488444091533265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (432469408125305222039259234997192937939415121 : Int) * (20795898829464073492489 : Int) * (75272597229120113402113365946160950156165443452428380908488444091533265625 : Int) = (8993590058212055540897177225636429084236946290569704315292446526169 : Int) * 17827533760235559164371618748907704128257320300625 * 4222266424591839889545225 := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogP2 * (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (8993590058212055540897177225636429084236946290569704315292446526169) (75272597229120113402113365946160950156165443452428380908488444091533265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75272597229120113402113365946160950156165443452428380908488444091533265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75272597229120113402113365946160950156165443452428380908488444091533265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8993590058212055540897177225636429084236946290569704315292446526169 : Int) * 75272597229120113402113365946160950156165443452428380908488444091533265625 = (8993590058212055540897177225636429084236946290569704315292446526169 : Int) * 75272597229120113402113365946160950156165443452428380908488444091533265625 := rfl
  have hBridge19 : (q11EdgeS004G010082F01LogP2 * (q11EdgeS004G010082F01LogY ^ 2)) = q11EdgeS004G010082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 2 q11EdgeS004G010082F01LogP2 q11EdgeS004G010082F01LogP3 q11EdgeS004G010082F01LogP2_exact hBridge19
theorem q11EdgeS004G010082F01LogP4_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F01LogP4 := by
  have hBridge1 : q11EdgeS004G010082F01LogP4 = N3.frac (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641) (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625) := rfl
  have hBridge2 : q11EdgeS004G010082F01LogP3 = N3.frac (8993590058212055540897177225636429084236946290569704315292446526169) (75272597229120113402113365946160950156165443452428380908488444091533265625) := rfl
  have hBridge3 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt4 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge8 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge10 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge9.trans hBridge8
  have hInt11 : (75272597229120113402113365946160950156165443452428380908488444091533265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8993590058212055540897177225636429084236946290569704315292446526169 : Int) * (20795898829464073492489 : Int) * (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 : Int) = (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641 : Int) * 75272597229120113402113365946160950156165443452428380908488444091533265625 * 4222266424591839889545225 := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogP3 * (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641) (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641 : Int) * 317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 = (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641 : Int) * 317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 := rfl
  have hBridge19 : (q11EdgeS004G010082F01LogP3 * (q11EdgeS004G010082F01LogY ^ 2)) = q11EdgeS004G010082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 3 q11EdgeS004G010082F01LogP3 q11EdgeS004G010082F01LogP4 q11EdgeS004G010082F01LogP3_exact hBridge19
theorem q11EdgeS004G010082F01LogP5_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F01LogP5 := by
  have hBridge1 : q11EdgeS004G010082F01LogP5 = N3.frac (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449) (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625) := rfl
  have hBridge2 : q11EdgeS004G010082F01LogP4 = N3.frac (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641) (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625) := rfl
  have hBridge3 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt4 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge8 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge10 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge9.trans hBridge8
  have hInt11 : (317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187029788964251814404955386905845881380167342953462823355939431593196845026901523563444641 : Int) * (20795898829464073492489 : Int) * (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 : Int) = (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449 : Int) * 317820959972338615510680332983921572240974445142814086742009667723361874017257240697113740375390625 * 4222266424591839889545225 := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogP4 * (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449) (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449 : Int) * 1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 = (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449 : Int) * 1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 := rfl
  have hBridge19 : (q11EdgeS004G010082F01LogP4 * (q11EdgeS004G010082F01LogY ^ 2)) = q11EdgeS004G010082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 4 q11EdgeS004G010082F01LogP4 q11EdgeS004G010082F01LogP5 q11EdgeS004G010082F01LogP4_exact hBridge19
theorem q11EdgeS004G010082F01LogP6_exact : (q11EdgeS004G010082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F01LogP6 := by
  have hBridge1 : q11EdgeS004G010082F01LogP6 = N3.frac (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561) (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625) := rfl
  have hBridge2 : q11EdgeS004G010082F01LogP5 = N3.frac (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449) (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625) := rfl
  have hBridge3 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hInt4 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge8 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge10 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge9.trans hBridge8
  have hInt11 : (1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3889452569396596997409258031834284983597925108732829604106491592295101165442440232735444598176588272120080801449 : Int) * (20795898829464073492489 : Int) * (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 : Int) = (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561 : Int) * 1341924768322752426874577445530324834551854703419496239415255940409765544891016839275985186875750149605104844927812978515625 * 4222266424591839889545225 := rfl
  have hBridge15 : (q11EdgeS004G010082F01LogP5 * (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561) (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561 : Int) * 5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 = (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561 : Int) * 5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 := rfl
  have hBridge19 : (q11EdgeS004G010082F01LogP5 * (q11EdgeS004G010082F01LogY ^ 2)) = q11EdgeS004G010082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01LogY ^ 2) 5 q11EdgeS004G010082F01LogP5 q11EdgeS004G010082F01LogP6 q11EdgeS004G010082F01LogP5_exact hBridge19
def q11EdgeS004G010082F01LogPositive : QI := ⟨((2893911017009 : Rat) / 1099511627776), ((2893911017011 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F01LogPositive_exact : logPos q11EdgeS004G010082F01LogArgument q11EdgeS004G010082F01LogK = q11EdgeS004G010082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082F01LogArgument q11EdgeS004G010082F01LogK q11EdgeS004G010082F01LogDown q11EdgeS004G010082F01LogUp q11EdgeS004G010082F01LogY q11EdgeS004G010082F01LogH0 q11EdgeS004G010082F01LogP6 q11EdgeS004G010082F01LogPositive
    q11EdgeS004G010082F01LogDown_exact q11EdgeS004G010082F01LogUp_exact q11EdgeS004G010082F01LogY_exact q11EdgeS004G010082F01LogH0_exact q11EdgeS004G010082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F01LogDown = N3.frac (955303795709) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F01LogUp = N3.frac (477651897855) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082F01LogY = N3.frac (-144207832067) (2054815423485) := rfl
  have hBridge7 : q11EdgeS004G010082F01LogH0 = N3.frac (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356) (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375) := rfl
  have hBridge8 : q11EdgeS004G010082F01LogP6 = N3.frac (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561) (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (955303795709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955303795708 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2054815423485 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054815423484 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-144207832067 : Int) * 1 < (0 : Int) * 2054815423485 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144207832066 rfl
  have hBridge16 : q11EdgeS004G010082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082F01LogY) = N3.frac (144207832067) (2054815423485) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-144207832067) (2054815423485))
  have hInt18 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-144207832067 : Int) * (34499450270188570479083989413164549367131527241187206231728364815390289078632013737931378794658711851999244963624006634806356 : Int) * (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) = (-4975090930967171148070537681282039214173034409898360441973979920458314264513949595209645221189908395331649675925086272521848783112217852 : Int) * 2054815423485 * 34442735720283978956447487768611670753497604054433736811658235803850648985536098874750286463144253839864357686480533115234375 := rfl
  have hBridge22 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0) = N3.frac (-4975090930967171148070537681282039214173034409898360441973979920458314264513949595209645221189908395331649675925086272521848783112217852) (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4975090930967171148070537681282039214173034409898360441973979920458314264513949595209645221189908395331649675925086272521848783112217852 : Int) * (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) = (-9950181861934342296141075362564078428346068819796720883947959840916628529027899190419290442379816790663299351850172545043697566224435704 : Int) * 1 * 70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) = N3.frac (-9950181861934342296141075362564078428346068819796720883947959840916628529027899190419290442379816790663299351850172545043697566224435704) (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11642509997514035981863388462657354821732603125538760894921040488528953479183078299785288349242669475325502345769523358621516059177422953050867447693819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144207832067 : Int) * (80884662135170724572758298545920817072151885950755166024038231403097070518374080383817967219723071344053100246836004409138315601816561 : Int) * (11642509997514035981863388462657354821732603125538760894921040488528953479183078299785288349242669475325502345769523358621516059177422953050867447693819580078125 : Int) = (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * 2054815423485 * 5665963893617340973919183051755082646968913685129001369011758106002035199719294314407835066534279886051048294586780963511839132168213715976806640625 := rfl
  have hBridge32 : ((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) = N3.frac (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587) (11642509997514035981863388462657354821732603125538760894921040488528953479183078299785288349242669475325502345769523358621516059177422953050867447693819580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2054815423485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-144207832067 : Int) * (-144207832067 : Int) * (4222266424591839889545225 : Int) = (20795898829464073492489 : Int) * 2054815423485 * 2054815423485 := rfl
  have hBridge37 : (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) = N3.frac (20795898829464073492489) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082F01LogY ^ 2) = (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogY) := pow_two q11EdgeS004G010082F01LogY
  have hBridge39 : (q11EdgeS004G010082F01LogY ^ 2) = N3.frac (20795898829464073492489) (4222266424591839889545225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4222266424591839889545225 - (20795898829464073492489 : Int) * 1) * (4222266424591839889545225 : Int) = (4201470525762375816052736 : Int) * 1 * 4222266424591839889545225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2)) = N3.frac (4201470525762375816052736) (4222266424591839889545225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11642509997514035981863388462657354821732603125538760894921040488528953479183078299785288349242669475325502345769523358621516059177422953050867447693819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4222266424591839889545225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11585167225722288864406089779202154503198694313009828361884027683467529760217042891352767192551060229979435653519113052803437311201549823379808819609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4201470525762375816052736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * 4222266424591839889545225 * (11585167225722288864406089779202154503198694313009828361884027683467529760217042891352767192551060229979435653519113052803437311201549823379808819609600000000000 : Int) = (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * 11642509997514035981863388462657354821732603125538760894921040488528953479183078299785288349242669475325502345769523358621516059177422953050867447693819580078125 * (4201470525762375816052736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))) = N3.frac (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587) (11585167225722288864406089779202154503198694313009828361884027683467529760217042891352767192551060229979435653519113052803437311201549823379808819609600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11585167225722288864406089779202154503198694313009828361884027683467529760217042891352767192551060229979435653519113052803437311201549823379808819609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * (5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 : Int) = (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * 1 * 11585167225722288864406089779202154503198694313009828361884027683467529760217042891352767192551060229979435653519113052803437311201549823379808819609600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2)))) = N3.frac (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587) (5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G010082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G010082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((477651897855 : Int) * 1099511627776 - (955303795709 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082F01LogUp - q11EdgeS004G010082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (955303795709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (955303795709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (955303795709 : Int) = (1 : Int) * 1099511627776 * (955303795709 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082F01LogUp - q11EdgeS004G010082F01LogDown) / q11EdgeS004G010082F01LogDown) = N3.frac (1) (955303795709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (89205787638061624255926891299856589674629946210175678386507013162699979153671230263416307382643163770841654532097170506586467296251933640024527910993920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9950181861934342296141075362564078428346068819796720883947959840916628529027899190419290442379816790663299351850172545043697566224435704 : Int) * 5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 - (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * 70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875) * (89205787638061624255926891299856589674629946210175678386507013162699979153671230263416307382643163770841654532097170506586467296251933640024527910993920000000000 : Int) = (-12541618745667940626516182079315404689740985300436724874441560927739184180486559176077721257301178575495409115047228543626715603186845162909542996082183834494283 : Int) * 70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 * 5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) = N3.frac (-12541618745667940626516182079315404689740985300436724874441560927739184180486559176077721257301178575495409115047228543626715603186845162909542996082183834494283) (89205787638061624255926891299856589674629946210175678386507013162699979153671230263416307382643163770841654532097170506586467296251933640024527910993920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (89205787638061624255926891299856589674629946210175678386507013162699979153671230263416307382643163770841654532097170506586467296251933640024527910993920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12541618745667940626516182079315404689740985300436724874441560927739184180486559176077721257301178575495409115047228543626715603186845162909542996082183834494283 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 89205787638061624255926891299856589674629946210175678386507013162699979153671230263416307382643163770841654532097170506586467296251933640024527910993920000000000) * (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 : Int) = (11464323340729424360032790482603877716793113645920478543987262253920727440338455410261743581114588656840022371027207190664115786910802177356931892532083215451732894610497 : Int) * 89205787638061624255926891299856589674629946210175678386507013162699979153671230263416307382643163770841654532097170506586467296251933640024527910993920000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogK : Rat) * L2.lo)) = N3.frac (11464323340729424360032790482603877716793113645920478543987262253920727440338455410261743581114588656840022371027207190664115786910802177356931892532083215451732894610497) (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9950181861934342296141075362564078428346068819796720883947959840916628529027899190419290442379816790663299351850172545043697566224435704 : Int) * 5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 + (11664201773984733503563039039690799476220305791503837613827209359365508129013346021875180321119135562628669459526442771922289776482008668827461587 : Int) * 70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875) * (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 : Int) = (-62708093728337906845507716747617474740692814119064286445115913047703391512191453592136738231218524099707593228359497903036810943747349781922136751075919743387017 : Int) * 70773464585057260723853472950424147929861568320044111898518551488377360688906444649074841852390822798605217514503011512388888570654296875 * 5792583612861144432203044889601077251599347156504914180942013841733764880108521445676383596275530114989717826759556526401718655600774911689904409804800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) = N3.frac (-62708093728337906845507716747617474740692814119064286445115913047703391512191453592136738231218524099707593228359497903036810943747349781922136751075919743387017) (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (955303795709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62708093728337906845507716747617474740692814119064286445115913047703391512191453592136738231218524099707593228359497903036810943747349781922136751075919743387017 : Int) * 955303795709 + (1 : Int) * 446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000) * (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 : Int) = (-62708093727871009362012136364749564156242624277624406963144417436493404978571936835760701045009637352962161200203787535846144437293505135146203223421519743387017 : Int) * 446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 * 955303795709 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogUp - q11EdgeS004G010082F01LogDown) / q11EdgeS004G010082F01LogDown)) = N3.frac (-62708093727871009362012136364749564156242624277624406963144417436493404978571936835760701045009637352962161200203787535846144437293505135146203223421519743387017) (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62708093727871009362012136364749564156242624277624406963144417436493404978571936835760701045009637352962161200203787535846144437293505135146203223421519743387017 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000) * (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 : Int) = (11464323340734001447653424171906501659933551537039192891668473055936411322092273762877777807917026939357436536287805027165134016103015693856279950177732025040452509436863 : Int) * 446028938190308121279634456499282948373149731050878391932535065813499895768356151317081536913215818854208272660485852532932336481259668200122639554969600000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogUp - q11EdgeS004G010082F01LogDown) / q11EdgeS004G010082F01LogDown)) + ((q11EdgeS004G010082F01LogK : Rat) * L2.hi)) = N3.frac (11464323340734001447653424171906501659933551537039192891668473055936411322092273762877777807917026939357436536287805027165134016103015693856279950177732025040452509436863) (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2893911017009 : Int) * 4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 ≤ (11464323340729424360032790482603877716793113645920478543987262253920727440338455410261743581114588656840022371027207190664115786910802177356931892532083215451732894610497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3309664706668738626642318484895830550235872780978727828530969852730605376244073990623552858457815053241086972007137272949720699594410559576084290486950113151813966364672 rfl
  have hInt115 : (11464323340729424360032790482603877716793113645920478543987262253920727440338455410261743581114588656840022371027207190664115786910802177356931892532083215451732894610497 : Int) * 1099511627776 < ((2893911017009 : Int)+1) * 4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046086642845989120229111754354979492470667561315006467685192899354354543368779049582321525460308177757040690692919880692196648855390887690738361417049886848186033635327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogK : Rat) * L2.lo))) = N3.frac (2893911017009) 1099511627776 := root129_rdn_cert (2893911017009 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2893911017011 : Int)-1) * 4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 < (11464323340734001447653424171906501659933551537039192891668473055936411322092273762877777807917026939357436536287805027165134016103015693856279950177732025040452509436863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3986474417390337369523178235979555540895598514019093587173853809632768044909761579696162051039503734283157755445541579887528461891825217060466473112730898549238229106687 rfl
  have hInt119 : (11464323340734001447653424171906501659933551537039192891668473055936411322092273762877777807917026939357436536287805027165134016103015693856279950177732025040452509436863 : Int) * 1099511627776 ≤ (2893911017011 : Int) * 4355751349514727746871430239250810042706540342293734296216162752084959919612853040205874383918123230998127662700057153641917348449801447266822651904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369276932124390377348252003271254501810941828274640709042308942452191874703091460509712332878619496714969907254515573754388886557976230206356178791269101450761770893312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogUp - q11EdgeS004G010082F01LogDown) / q11EdgeS004G010082F01LogDown)) + ((q11EdgeS004G010082F01LogK : Rat) * L2.hi))) = N3.frac (2893911017011) 1099511627776 := root129_rup_cert (2893911017011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082F01LogPositive.lo = N3.frac (2893911017009) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G010082F01LogPositive.hi = N3.frac (2893911017011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2893911017009 : Int) * 1099511627776 = (2893911017009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogK : Rat) * L2.lo))) = q11EdgeS004G010082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2893911017011 : Int) * 1099511627776 = (2893911017011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082F01LogY * q11EdgeS004G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082F01LogY) * q11EdgeS004G010082F01LogP6) / ((1 : Rat) - (q11EdgeS004G010082F01LogY ^ 2))))) + ((q11EdgeS004G010082F01LogUp - q11EdgeS004G010082F01LogDown) / q11EdgeS004G010082F01LogDown)) + ((q11EdgeS004G010082F01LogK : Rat) * L2.hi))) = q11EdgeS004G010082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082F01LogValue : QI := ⟨((2893911017009 : Rat) / 1099511627776), ((2893911017011 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082F01LogValue_exact : logI q11EdgeS004G010082F01LogArgument = q11EdgeS004G010082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082F01LogArgument q11EdgeS004G010082F01LogK q11EdgeS004G010082F01LogPositive q11EdgeS004G010082F01LogValue q11EdgeS004G010082F01LogK_exact q11EdgeS004G010082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F01LogArgument = N3.frac (103135873363354766263133652686987482156441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (103135873363354766263133652686987482156441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103135873363354766263133652686987482156440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F01LogPositive.lo = N3.frac (2893911017009) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G010082F01LogPositive.hi = N3.frac (2893911017011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082F01LogValue.lo = N3.frac (2893911017009) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G010082F01LogValue.hi = N3.frac (2893911017011) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2893911017009 : Int) * 1099511627776 = (2893911017009 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G010082F01LogPositive.lo = q11EdgeS004G010082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2893911017011 : Int) * 1099511627776 = (2893911017011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082F01LogPositive.hi = q11EdgeS004G010082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082F01AtanMagnitude : Rat := ((315997895492594188229 : Rat) / 57281789493750000000)
def q11EdgeS004G010082F01AtanReduced : Rat := ((57281789493750000000 : Rat) / 315997895492594188229)
def q11EdgeS004G010082F01AtanRatio : Rat := ((-86870737517594188229 : Rat) / 1321273371464126752916)
def q11EdgeS004G010082F01AtanDown : Rat := ((-72290404149 : Rat) / 1099511627776)
def q11EdgeS004G010082F01AtanUp : Rat := ((-18072601037 : Rat) / 274877906944)
def q11EdgeS004G010082F01AtanIndex : Nat := 1
theorem q11EdgeS004G010082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082F01AtanArgument = q11EdgeS004G010082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082F01AtanArgument = N3.frac (315997895492594188229) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (315997895492594188229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315997895492594188229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082F01AtanMagnitude = N3.frac (315997895492594188229) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315997895492594188229 : Int) * 57281789493750000000 = (315997895492594188229 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082F01AtanArgument = q11EdgeS004G010082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082F01AtanMagnitude = q11EdgeS004G010082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G010082F01AtanMagnitude = N3.frac (315997895492594188229) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (315997895492594188229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258716105998844188228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (315997895492594188229 : Int) = (57281789493750000000 : Int) * 1 * (315997895492594188229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082F01AtanMagnitude) = N3.frac (57281789493750000000) (315997895492594188229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082F01AtanReduced = N3.frac (57281789493750000000) (315997895492594188229) := rfl
  have hInt14 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 315997895492594188229 = (57281789493750000000 : Int) * 315997895492594188229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082F01AtanMagnitude) = q11EdgeS004G010082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082F01AtanIndex_exact : atIdx q11EdgeS004G010082F01AtanReduced = q11EdgeS004G010082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G010082F01AtanReduced = N3.frac (57281789493750000000) (315997895492594188229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (315997895492594188229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315997895492594188228 rfl
  have hInt12 : (1 : Int) * 315997895492594188229 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142256420457405811771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (315997895492594188229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315997895492594188228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (57281789493750000000 : Int) * 8 < (3 : Int) * 315997895492594188229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489739370527782564686 rfl
  have hBridge25 : q11EdgeS004G010082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082F01AtanIndex]
theorem q11EdgeS004G010082F01AtanRatio_exact : (q11EdgeS004G010082F01AtanReduced - (q11EdgeS004G010082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082F01AtanReduced * ((q11EdgeS004G010082F01AtanIndex : Rat) / 4)) = q11EdgeS004G010082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G010082F01AtanReduced = N3.frac (57281789493750000000) (315997895492594188229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1263991581970376752916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 4 - (1 : Int) * 315997895492594188229) * (1263991581970376752916 : Int) = (-86870737517594188229 : Int) * 315997895492594188229 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082F01AtanReduced - ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-86870737517594188229) (1263991581970376752916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (1 : Int) * (315997895492594188229 : Int) = (14320447373437500000 : Int) * 315997895492594188229 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082F01AtanReduced * ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14320447373437500000) (315997895492594188229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 315997895492594188229 + (14320447373437500000 : Int) * 1) * (315997895492594188229 : Int) = (330318342866031688229 : Int) * 1 * 315997895492594188229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082F01AtanReduced * ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (330318342866031688229) (315997895492594188229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1263991581970376752916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (315997895492594188229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1321273371464126752916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330318342866031688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-86870737517594188229 : Int) * 315997895492594188229 * (1321273371464126752916 : Int) = (-86870737517594188229 : Int) * 1263991581970376752916 * (330318342866031688229 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082F01AtanReduced - ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F01AtanReduced * ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-86870737517594188229) (1321273371464126752916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082F01AtanRatio = N3.frac (-86870737517594188229) (1321273371464126752916) := rfl
  have hInt35 : (1321273371464126752916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1321273371464126752916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-86870737517594188229 : Int) * 1321273371464126752916 = (-86870737517594188229 : Int) * 1321273371464126752916 := rfl
  have hBridge38 : ((q11EdgeS004G010082F01AtanReduced - ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082F01AtanReduced * ((q11EdgeS004G010082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082F01AtanDown_exact : rdn q11EdgeS004G010082F01AtanRatio = q11EdgeS004G010082F01AtanDown := by
  have hBridge1 : q11EdgeS004G010082F01AtanRatio = N3.frac (-86870737517594188229) (1321273371464126752916) := rfl
  have hInt2 : 0 < (1321273371464126752916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-72290404149 : Int) * 1321273371464126752916 ≤ (-86870737517594188229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381907484595575599780 rfl
  have hInt4 : (-86870737517594188229 : Int) * 1099511627776 < ((-72290404149 : Int)+1) * 1321273371464126752916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939365886868551153135 rfl
  have hBridge5 : (rdn q11EdgeS004G010082F01AtanRatio) = N3.frac (-72290404149) 1099511627776 := root129_rdn_cert (-72290404149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72290404149 : Int) * 1099511627776 = (-72290404149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082F01AtanRatio) = q11EdgeS004G010082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082F01AtanUp_exact : rup q11EdgeS004G010082F01AtanRatio = q11EdgeS004G010082F01AtanUp := by
  have hBridge1 : q11EdgeS004G010082F01AtanRatio = N3.frac (-86870737517594188229) (1321273371464126752916) := rfl
  have hInt2 : 0 < (1321273371464126752916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-72290404148 : Int)-1) * 1321273371464126752916 < (-86870737517594188229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381907484595575599779 rfl
  have hInt4 : (-86870737517594188229 : Int) * 1099511627776 ≤ (-72290404148 : Int) * 1321273371464126752916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939365886868551153136 rfl
  have hBridge5 : (rup q11EdgeS004G010082F01AtanRatio) = N3.frac (-72290404148) 1099511627776 := root129_rup_cert (-72290404148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082F01AtanUp = N3.frac (-18072601037) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72290404148 : Int) * 274877906944 = (-18072601037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082F01AtanRatio) = q11EdgeS004G010082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082F01AtanH0 : Rat := ((992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G010082F01AtanH1 : Rat := ((820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G010082F01AtanH2 : Rat := ((135628559755839597853994442945947737350180594669250579781536887862377096677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G010082F01AtanH3 : Rat := ((16022657503859166614212460554959188205476499472215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G010082F01AtanH4 : Rat := ((13251150892972689114040127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082F01AtanP1 : Rat := ((5225902532025756414201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082F01AtanP2 : Rat := ((27310057274233212044377156706736493474468401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082F01AtanP3 : Rat := ((142719697459183770328211663250780662746227284352782073754442162601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082F01AtanP4 : Rat := ((745839228321898379653907946494136289736433475632980940563427705082428749235649547496801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082F01AtanP5 : Rat := ((3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082F01AtanP6 : Rat := ((20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082F01AtanH6_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 6 0 = q11EdgeS004G010082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082F01AtanH5_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 5 1 = q11EdgeS004G010082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5225902532025756414201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH6)) = q11EdgeS004G010082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F01AtanDown ^ 2) 5 0 q11EdgeS004G010082F01AtanH6 q11EdgeS004G010082F01AtanH5 q11EdgeS004G010082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cbc5d92ebaa27777 : q11EdgeS004G010082F01AtanH4 = N3.frac (13251150892972689114040127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanH4_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 4 2 = q11EdgeS004G010082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH4 = N3.frac (13251150892972689114040127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbc5d92ebaa27777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5225902532025756414201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5225902532025756414201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH5) = N3.frac (-5225902532025756414201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5225902532025756414201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251150892972689114040127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH5)) = N3.frac (13251150892972689114040127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251150892972689114040127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251150892972689114040127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH5)) = q11EdgeS004G010082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F01AtanDown ^ 2) 4 1 q11EdgeS004G010082F01AtanH5 q11EdgeS004G010082F01AtanH4 q11EdgeS004G010082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_029ac0387a66fc8f : q11EdgeS004G010082F01AtanH3 = N3.frac (16022657503859166614212460554959188205476499472215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanH3_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 3 3 = q11EdgeS004G010082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH3 = N3.frac (16022657503859166614212460554959188205476499472215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_029ac0387a66fc8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F01AtanH4 = N3.frac (13251150892972689114040127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbc5d92ebaa27777
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5225902532025756414201 : Int) * (13251150892972689114040127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7694358111537926575438943559989287248394071503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH4) = N3.frac (-7694358111537926575438943559989287248394071503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7694358111537926575438943559989287248394071503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16022657503859166614212460554959188205476499472215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH4)) = N3.frac (16022657503859166614212460554959188205476499472215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16022657503859166614212460554959188205476499472215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16022657503859166614212460554959188205476499472215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH4)) = q11EdgeS004G010082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F01AtanDown ^ 2) 3 2 q11EdgeS004G010082F01AtanH4 q11EdgeS004G010082F01AtanH3 q11EdgeS004G010082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac0ceea5d15f68ec : q11EdgeS004G010082F01AtanH2 = N3.frac (135628559755839597853994442945947737350180594669250579781536887862377096677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanH2_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 2 4 = q11EdgeS004G010082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH2 = N3.frac (135628559755839597853994442945947737350180594669250579781536887862377096677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac0ceea5d15f68ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F01AtanH3 = N3.frac (16022657503859166614212460554959188205476499472215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_029ac0387a66fc8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5225902532025756414201 : Int) * (16022657503859166614212460554959188205476499472215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-83732846419199104783892922251397673707133078034415998765357927430925215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH3) = N3.frac (-83732846419199104783892922251397673707133078034415998765357927430925215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-83732846419199104783892922251397673707133078034415998765357927430925215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135628559755839597853994442945947737350180594669250579781536887862377096677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH3)) = N3.frac (135628559755839597853994442945947737350180594669250579781536887862377096677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135628559755839597853994442945947737350180594669250579781536887862377096677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135628559755839597853994442945947737350180594669250579781536887862377096677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH3)) = q11EdgeS004G010082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F01AtanDown ^ 2) 2 3 q11EdgeS004G010082F01AtanH3 q11EdgeS004G010082F01AtanH2 q11EdgeS004G010082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_248bd473e08be1f3 : q11EdgeS004G010082F01AtanH1 = N3.frac (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanH1_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 1 5 = q11EdgeS004G010082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH1 = N3.frac (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_248bd473e08be1f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F01AtanH2 = N3.frac (135628559755839597853994442945947737350180594669250579781536887862377096677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac0ceea5d15f68ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5225902532025756414201 : Int) * (135628559755839597853994442945947737350180594669250579781536887862377096677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-708781633843048761573607809816002571352847832916992317001255339662509197239286960150468632710077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH2) = N3.frac (-708781633843048761573607809816002571352847832916992317001255339662509197239286960150468632710077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-708781633843048761573607809816002571352847832916992317001255339662509197239286960150468632710077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH2)) = N3.frac (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH2)) = q11EdgeS004G010082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F01AtanDown ^ 2) 1 4 q11EdgeS004G010082F01AtanH2 q11EdgeS004G010082F01AtanH1 q11EdgeS004G010082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_551b4fa2650a0602 : q11EdgeS004G010082F01AtanH0 = N3.frac (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanH0_exact : hsum (-q11EdgeS004G010082F01AtanDown ^ 2) 0 6 = q11EdgeS004G010082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge8 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (-5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082F01AtanH0 = N3.frac (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_551b4fa2650a0602
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082F01AtanH1 = N3.frac (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_248bd473e08be1f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5225902532025756414201 : Int) * (820228663928021235437362533445829556407982697608560339478607252992567066833828750878388997572451529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1428811683887183129743181311175581270825114368765219306352826871838110997511132748872471343147047509483149557695973254443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH1) = N3.frac (-1428811683887183129743181311175581270825114368765219306352826871838110997511132748872471343147047509483149557695973254443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1428811683887183129743181311175581270825114368765219306352826871838110997511132748872471343147047509483149557695973254443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH1)) = N3.frac (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082F01AtanDown ^ 2)) * q11EdgeS004G010082F01AtanH1)) = q11EdgeS004G010082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082F01AtanDown ^ 2) 0 5 q11EdgeS004G010082F01AtanH1 q11EdgeS004G010082F01AtanH0 q11EdgeS004G010082F01AtanH1_exact hBridge33
theorem q11EdgeS004G010082F01AtanP0_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20f09362b88380db : q11EdgeS004G010082F01AtanP1 = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanP1_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP1 = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f09362b88380db
  have hBridge2 : q11EdgeS004G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge10 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5225902532025756414201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01AtanP0 * (q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5225902532025756414201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5225902532025756414201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F01AtanP0 * (q11EdgeS004G010082F01AtanDown ^ 2)) = q11EdgeS004G010082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01AtanDown ^ 2) 0 q11EdgeS004G010082F01AtanP0 q11EdgeS004G010082F01AtanP1 q11EdgeS004G010082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e58bb19022b0e9ac : q11EdgeS004G010082F01AtanP2 = N3.frac (27310057274233212044377156706736493474468401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanP2_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP2 = N3.frac (27310057274233212044377156706736493474468401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e58bb19022b0e9ac
  have hBridge2 : q11EdgeS004G010082F01AtanP1 = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f09362b88380db
  have hBridge3 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge10 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5225902532025756414201 : Int) * (5225902532025756414201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27310057274233212044377156706736493474468401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01AtanP1 * (q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (27310057274233212044377156706736493474468401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27310057274233212044377156706736493474468401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27310057274233212044377156706736493474468401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F01AtanP1 * (q11EdgeS004G010082F01AtanDown ^ 2)) = q11EdgeS004G010082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01AtanDown ^ 2) 1 q11EdgeS004G010082F01AtanP1 q11EdgeS004G010082F01AtanP2 q11EdgeS004G010082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_389b089b074ff37f : q11EdgeS004G010082F01AtanP3 = N3.frac (142719697459183770328211663250780662746227284352782073754442162601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanP3_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP3 = N3.frac (142719697459183770328211663250780662746227284352782073754442162601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_389b089b074ff37f
  have hBridge2 : q11EdgeS004G010082F01AtanP2 = N3.frac (27310057274233212044377156706736493474468401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e58bb19022b0e9ac
  have hBridge3 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge10 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27310057274233212044377156706736493474468401 : Int) * (5225902532025756414201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (142719697459183770328211663250780662746227284352782073754442162601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01AtanP2 * (q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (142719697459183770328211663250780662746227284352782073754442162601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142719697459183770328211663250780662746227284352782073754442162601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (142719697459183770328211663250780662746227284352782073754442162601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F01AtanP2 * (q11EdgeS004G010082F01AtanDown ^ 2)) = q11EdgeS004G010082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01AtanDown ^ 2) 2 q11EdgeS004G010082F01AtanP2 q11EdgeS004G010082F01AtanP3 q11EdgeS004G010082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1c469b21b2ee38f : q11EdgeS004G010082F01AtanP4 = N3.frac (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanP4_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP4 = N3.frac (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1c469b21b2ee38f
  have hBridge2 : q11EdgeS004G010082F01AtanP3 = N3.frac (142719697459183770328211663250780662746227284352782073754442162601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_389b089b074ff37f
  have hBridge3 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge10 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142719697459183770328211663250780662746227284352782073754442162601 : Int) * (5225902532025756414201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01AtanP3 * (q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F01AtanP3 * (q11EdgeS004G010082F01AtanDown ^ 2)) = q11EdgeS004G010082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01AtanDown ^ 2) 3 q11EdgeS004G010082F01AtanP3 q11EdgeS004G010082F01AtanP4 q11EdgeS004G010082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d9cc1d01138fc23 : q11EdgeS004G010082F01AtanP5 = N3.frac (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanP5_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP5 = N3.frac (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d9cc1d01138fc23
  have hBridge2 : q11EdgeS004G010082F01AtanP4 = N3.frac (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1c469b21b2ee38f
  have hBridge3 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge10 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (745839228321898379653907946494136289736433475632980940563427705082428749235649547496801 : Int) * (5225902532025756414201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01AtanP4 * (q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F01AtanP4 * (q11EdgeS004G010082F01AtanDown ^ 2)) = q11EdgeS004G010082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01AtanDown ^ 2) 4 q11EdgeS004G010082F01AtanP4 q11EdgeS004G010082F01AtanP5 q11EdgeS004G010082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a41ab34d2446b43d : q11EdgeS004G010082F01AtanP6 = N3.frac (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanP6_exact : (q11EdgeS004G010082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G010082F01AtanP6 = N3.frac (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a41ab34d2446b43d
  have hBridge2 : q11EdgeS004G010082F01AtanP5 = N3.frac (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d9cc1d01138fc23
  have hBridge3 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72290404149 : Int) * (-72290404149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5225902532025756414201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082F01AtanDown ^ 2) = (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanDown) := pow_two q11EdgeS004G010082F01AtanDown
  have hBridge10 : (q11EdgeS004G010082F01AtanDown ^ 2) = N3.frac (5225902532025756414201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3897683111771544997372067846103624163784941633056152325717043448350703875624595942640570359700737829278471001 : Int) * (5225902532025756414201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082F01AtanP5 * (q11EdgeS004G010082F01AtanDown ^ 2)) = N3.frac (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082F01AtanP5 * (q11EdgeS004G010082F01AtanDown ^ 2)) = q11EdgeS004G010082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082F01AtanDown ^ 2) 5 q11EdgeS004G010082F01AtanP5 q11EdgeS004G010082F01AtanP6 q11EdgeS004G010082F01AtanP5_exact hBridge19
def q11EdgeS004G010082F01AtanSeries : QI := ⟨((-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469 : Rat) / (5005 * 2 ^ 520)), ((-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G010082F01AtanShifted : QI := ⟨((293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211 : Rat) / (477313995361328125 * 2 ^ 520)), ((293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G010082F01AtanPositive : QI := ⟨((2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G010082F01AtanValue : QI := ⟨((764969223091 : Rat) / 549755813888), ((191242305773 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e46407b346342a0b : q11EdgeS004G010082F01AtanSeries.lo = N3.frac (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8607ed16e0d3c7d6 : q11EdgeS004G010082F01AtanSeries.hi = N3.frac (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanSeries_exact : atser q11EdgeS004G010082F01AtanRatio = q11EdgeS004G010082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082F01AtanRatio q11EdgeS004G010082F01AtanDown q11EdgeS004G010082F01AtanUp q11EdgeS004G010082F01AtanH0 q11EdgeS004G010082F01AtanP6 q11EdgeS004G010082F01AtanSeries
    q11EdgeS004G010082F01AtanDown_exact q11EdgeS004G010082F01AtanUp_exact q11EdgeS004G010082F01AtanH0_exact q11EdgeS004G010082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F01AtanDown = N3.frac (-72290404149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082F01AtanUp = N3.frac (-18072601037) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G010082F01AtanH0 = N3.frac (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_551b4fa2650a0602
  have hBridge7 : q11EdgeS004G010082F01AtanP6 = N3.frac (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a41ab34d2446b43d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-72290404149 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72290404148 rfl
  have hBridge11 : q11EdgeS004G010082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-72290404149 : Int) * (992737391379572623887785699909983990346111615870485833133451025396311223478972727183540989669706017593339571651811811695317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-71765387236653293643744399871195575582240123101940863318196149676997801239079596251446896644130482033839821965304019375546350780670233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanH0) = N3.frac (-71765387236653293643744399871195575582240123101940863318196149676997801239079596251446896644130482033839821965304019375546350780670233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082F01AtanDown) = N3.frac (72290404149) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-72290404149) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (72290404149 : Int) * (20368912042840946347969653194866740287852228051590038557729989685082472242989623097452766489366151152145881099150680456073723085201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) = N3.frac (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) / (13 : Rat)) = N3.frac (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-71765387236653293643744399871195575582240123101940863318196149676997801239079596251446896644130482033839821965304019375546350780670233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanH0) - (((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) / (13 : Rat))) = N3.frac (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-71765387236653293643744399871195575582240123101940863318196149676997801239079596251446896644130482033839821965304019375546350780670233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1472476883652405213620351815044285707607058161039558709400794022352213154841794385728045701954402977629247733263303030817925083568291450898949 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1127867384605419730467978857176568942201325111101880289361520405098439727535369222962080873572992303237716149317907040784507393248066342831223040900677021871739 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanH0) + (((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) / (13 : Rat))) = N3.frac (-1127867384605419730467978857176568942201325111101880289361520405098439727535369222962080873572992303237716149317907040784507393248066342831223040900677021871739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18072601037 : Int) * 1099511627776 - (-72290404149 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G010082F01AtanUp - q11EdgeS004G010082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1127867384605419730467978857176568942201325111101880289361520405098439727535369222962080873572992303237716149317907040784507393248066342831223040900677021871739 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanH0) + (((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F01AtanUp - q11EdgeS004G010082F01AtanDown)) = N3.frac (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082F01AtanSeries.lo = N3.frac (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e46407b346342a0b
  have hBridge53 : q11EdgeS004G010082F01AtanSeries.hi = N3.frac (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8607ed16e0d3c7d6
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanH0) - (((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) / (13 : Rat))) = q11EdgeS004G010082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082F01AtanDown * q11EdgeS004G010082F01AtanH0) + (((-q11EdgeS004G010082F01AtanDown) * q11EdgeS004G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G010082F01AtanUp - q11EdgeS004G010082F01AtanDown)) = q11EdgeS004G010082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8da3ae838f190105 : q11EdgeS004G010082F01AtanShifted.lo = N3.frac (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edb88fd08e323c81 : q11EdgeS004G010082F01AtanShifted.hi = N3.frac (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanShifted_exact : atanS q11EdgeS004G010082F01AtanReduced = q11EdgeS004G010082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082F01AtanReduced q11EdgeS004G010082F01AtanRatio q11EdgeS004G010082F01AtanIndex q11EdgeS004G010082F01AtanSeries q11EdgeS004G010082F01AtanShifted
    q11EdgeS004G010082F01AtanIndex_exact q11EdgeS004G010082F01AtanRatio_exact q11EdgeS004G010082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082F01AtanSeries.lo = N3.frac (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e46407b346342a0b
  have hBridge9 : q11EdgeS004G010082F01AtanSeries.hi = N3.frac (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8607ed16e0d3c7d6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1127867384605420864275179269528583429872222695201875146796304405558645966146766434166210101754669313832906654208199815305262005991400072633537388485094214062469 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082F01AtanSeries.lo) = N3.frac (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1127867384589795378973647316058504048066210313741608555657482224488389646952444237409287946644290171191883372002252106994244753100474625712948203032719039540859 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082F01AtanSeries.hi) = N3.frac (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082F01AtanShifted.lo = N3.frac (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8da3ae838f190105
  have hBridge21 : q11EdgeS004G010082F01AtanShifted.hi = N3.frac (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb88fd08e323c81
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082F01AtanSeries.lo) = q11EdgeS004G010082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082F01AtanSeries.hi) = q11EdgeS004G010082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eaddffc7dafc9e89 : q11EdgeS004G010082F01AtanPositive.lo = N3.frac (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee3677a9731914dc : q11EdgeS004G010082F01AtanPositive.hi = N3.frac (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082F01AtanPositive_exact : atanP q11EdgeS004G010082F01AtanMagnitude = q11EdgeS004G010082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082F01AtanMagnitude q11EdgeS004G010082F01AtanReduced q11EdgeS004G010082F01AtanShifted q11EdgeS004G010082F01AtanPositive
    q11EdgeS004G010082F01AtanReduced_exact q11EdgeS004G010082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F01AtanMagnitude = N3.frac (315997895492594188229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (315997895492594188229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258716105998844188228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082F01AtanShifted.lo = N3.frac (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8da3ae838f190105
  have hBridge24 : q11EdgeS004G010082F01AtanShifted.hi = N3.frac (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb88fd08e323c81
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (293794567235164402106242543612263550117212410503659072573956988179503916817410858772634536448345612142548439449327310714933744688297818249319708355272863894700857149850142837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F01AtanShifted.hi) = N3.frac (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (293794567233674239701620440325612598404652062473600310577568008768619673541926631938323451820880897025866702197334294628481392075855819899646915824992392443524029431916771211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F01AtanShifted.lo) = N3.frac (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082F01AtanPositive.lo = N3.frac (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaddffc7dafc9e89
  have hBridge46 : q11EdgeS004G010082F01AtanPositive.hi = N3.frac (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee3677a9731914dc
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082F01AtanShifted.hi) = q11EdgeS004G010082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082F01AtanShifted.lo) = q11EdgeS004G010082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082F01AtanValue_exact : atanI q11EdgeS004G010082F01AtanArgument = q11EdgeS004G010082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082F01AtanArgument q11EdgeS004G010082F01AtanMagnitude q11EdgeS004G010082F01AtanPositive q11EdgeS004G010082F01AtanValue
    q11EdgeS004G010082F01AtanMagnitude_exact q11EdgeS004G010082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F01AtanArgument = N3.frac (315997895492594188229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (315997895492594188229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315997895492594188229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082F01AtanPositive.lo = N3.frac (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaddffc7dafc9e89
  have hBridge10 : q11EdgeS004G010082F01AtanPositive.hi = N3.frac (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee3677a9731914dc
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1529938446182 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 986742275283900011527562226529408867207284727583139776142960756487936875259837505347981121803002451125589152741127019402314684856244857049068614020844523030328577462766665728 rfl
  have hInt13 : (2279691319260446367890753970595002945097169013266554989413574381450786878092000435961655013296086315800415652328211921997313945918339081240358488531239907676797467264832747403 : Int) * 1099511627776 < ((1529938446182 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 651589723968118994414039216732804508477144616461414150993426573244178089840702109371095559406112579528429632664716796137798552044970782174122314037638164969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G010082F01AtanPositive.lo) = N3.frac (1529938446182) 1099511627776 := root129_rdn_cert (1529938446182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1529938446184 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 986861176195353553115827390670696711073175444576733665975694381561178807734396833437042630919457571721938080748404228921337955826729918417192209047887637379257458715938258943 rfl
  have hInt17 : (2279691319261936530303567733877913991839437368512924818288385507581893891003166599444626672749053728990692772986250513237036392457810298667731847246026457324090249623058532469 : Int) * 1099511627776 ≤ (1529938446184 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 651470823056665452825774052591516664611253899467820261160692948170936157366142781282034050289657458932080704657439586618775281074485720805998719010595050620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G010082F01AtanPositive.hi) = N3.frac (1529938446184) 1099511627776 := root129_rup_cert (1529938446184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082F01AtanValue.lo = N3.frac (764969223091) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082F01AtanValue.hi = N3.frac (191242305773) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1529938446182 : Int) * 549755813888 = (764969223091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082F01AtanPositive.lo) = q11EdgeS004G010082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1529938446184 : Int) * 137438953472 = (191242305773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082F01AtanPositive.hi) = q11EdgeS004G010082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082F01 : EV := ⟨⟨((2292119330807 : Rat) / 1099511627776), ((2292119330813 : Rat) / 1099511627776)⟩, ⟨((2893911017009 : Rat) / 2199023255552), ((2893911017011 : Rat) / 2199023255552)⟩, ⟨((764969223091 : Rat) / 549755813888), ((191242305773 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G010082F01AtU_exact : edge q11EdgeS004G010082F01U q11EdgeS004G010082Y = q11EdgeS004G010082F01 := by
  refine q11Edge082_exact q11EdgeS004G010082F01U q11EdgeS004G010082Y q11EdgeS004G010082F01LogArgument q11EdgeS004G010082F01AtanArgument q11EdgeS004G010082F01LogValue q11EdgeS004G010082F01AtanValue q11EdgeS004G010082F01
    q11EdgeS004G010082F01LogArgument_exact q11EdgeS004G010082F01AtanArgument_exact q11EdgeS004G010082F01LogValue_exact q11EdgeS004G010082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082F01U = N3.frac (315997895492594188229) (86133886866642605000) := rfl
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
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (315997895492594188229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315997895492594188229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082F01LogValue.lo = N3.frac (2893911017009) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G010082F01LogValue.hi = N3.frac (2893911017011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2893911017009 : Int) * (2199023255552 : Int) = (2893911017009 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) = N3.frac (2893911017009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2893911017011 : Int) * (2199023255552 : Int) = (2893911017011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) = N3.frac (2893911017011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082F01AtanValue.lo = N3.frac (764969223091) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082F01AtanValue.hi = N3.frac (191242305773) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2893911017009 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (694887761457 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) - (1 : Rat)) = N3.frac (694887761457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (315997895492594188229 : Int) * (694887761457 : Int) * (189410420310832077719165992960000 : Int) = (219583070223971805780177909289653 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) - (1 : Rat))) = N3.frac (219583070223971805780177909289653) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (764969223091 : Int) * (591907563471350242872393728 : Int) = (547735075078701796252265625 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.lo) = N3.frac (547735075078701796252265625) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((219583070223971805780177909289653 : Int) * 591907563471350242872393728 + (547735075078701796252265625 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (394858294249156380580902909289653 : Int) * 189410420310832077719165992960000 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.lo)) = N3.frac (394858294249156380580902909289653) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2893911017011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (694887761459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) - (1 : Rat)) = N3.frac (694887761459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (315997895492594188229 : Int) * (694887761459 : Int) * (189410420310832077719165992960000 : Int) = (219583070224603801571163097666111 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) - (1 : Rat))) = N3.frac (219583070224603801571163097666111) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (147976890867837560718098432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (191242305773 : Int) * (147976890867837560718098432 : Int) = (136933768769854454655234375 : Int) * 17226777373328521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.hi) = N3.frac (136933768769854454655234375) (147976890867837560718098432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (147976890867837560718098432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((219583070224603801571163097666111 : Int) * 147976890867837560718098432 + (136933768769854454655234375 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (394858294250017503529863097666111 : Int) * 189410420310832077719165992960000 * 147976890867837560718098432 := rfl
  have hBridge77 : ((q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.hi)) = N3.frac (394858294250017503529863097666111) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2292119330807 : Int) * 189410420310832077719165992960000 ≤ (394858294249156380580902909289653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7688812280943591253568785481728 rfl
  have hInt80 : (394858294249156380580902909289653 : Int) * 1099511627776 < ((2292119330807 : Int)+1) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181721608029888486465597207478271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.lo))) = N3.frac (2292119330807) 1099511627776 := root129_rdn_cert (2292119330807 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2292119330813 : Int)-1) * 189410420310832077719165992960000 < (394858294250017503529863097666111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7451406053269291076669077979135 rfl
  have hInt84 : (394858294250017503529863097666111 : Int) * 1099511627776 ≤ (2292119330813 : Int) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181959014257562786642496914980864 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.hi))) = N3.frac (2292119330813) 1099511627776 := root129_rup_cert (2292119330813 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082F01.g.lo = N3.frac (2292119330807) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2292119330807 : Int) * 1099511627776 = (2292119330807 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.lo))) = q11EdgeS004G010082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082F01.g.hi = N3.frac (2292119330813) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2292119330813 : Int) * 1099511627776 = (2292119330813 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082F01AtanValue.hi))) = q11EdgeS004G010082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082F01.l.lo = N3.frac (2893911017009) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2893911017009 : Int) * 2199023255552 = (2893911017009 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.lo) = q11EdgeS004G010082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082F01.l.hi = N3.frac (2893911017011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2893911017011 : Int) * 2199023255552 = (2893911017011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082F01LogValue.hi) = q11EdgeS004G010082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082F01.a.lo = N3.frac (764969223091) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (764969223091 : Int) * 549755813888 = (764969223091 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082F01AtanValue.lo = q11EdgeS004G010082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082F01.a.hi = N3.frac (191242305773) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (191242305773 : Int) * 137438953472 = (191242305773 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G010082F01AtanValue.hi = q11EdgeS004G010082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082F01_exact : edge (q11EdgeS004G010082X + frequencyEdge 1) q11EdgeS004G010082Y = q11EdgeS004G010082F01 := by
  rw [q11EdgeS004G010082F01U_exact]
  exact q11EdgeS004G010082F01AtU_exact

end Li2Lean.P0.Q11Data
end
