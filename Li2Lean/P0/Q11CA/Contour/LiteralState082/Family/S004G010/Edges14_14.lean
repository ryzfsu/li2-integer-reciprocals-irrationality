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
def q11EdgeS004G010082E0U : Rat := ((186797065192630280729 : Rat) / 86133886866642605000)
def q11EdgeS004G010082E0LogArgument : Rat := ((38174346972186055059002008323733348771441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082E0AtanArgument : Rat := ((186797065192630280729 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082E0U_exact : q11EdgeS004G010082X = q11EdgeS004G010082E0U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082E0U = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186797065192630280729 : Int) * 86133886866642605000 = (186797065192630280729 : Int) * 86133886866642605000 := rfl
  have hBridge6 : q11EdgeS004G010082X = q11EdgeS004G010082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G010082E0LogArgument_exact : q11EdgeS004G010082E0U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082E0LogArgument := by
  have hBridge1 : q11EdgeS004G010082E0U = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186797065192630280729 : Int) * (186797065192630280729 : Int) * (7419046466755587434695464801186025000000 : Int) = (34893143564579767177712945823733348771441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082E0U * q11EdgeS004G010082E0U) = N3.frac (34893143564579767177712945823733348771441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0U ^ 2) = (q11EdgeS004G010082E0U * q11EdgeS004G010082E0U) := pow_two q11EdgeS004G010082E0U
  have hBridge8 : (q11EdgeS004G010082E0U ^ 2) = N3.frac (34893143564579767177712945823733348771441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((34893143564579767177712945823733348771441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (38174346972186055059002008323733348771441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082E0U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (38174346972186055059002008323733348771441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082E0LogArgument = N3.frac (38174346972186055059002008323733348771441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38174346972186055059002008323733348771441 : Int) * 7419046466755587434695464801186025000000 = (38174346972186055059002008323733348771441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082E0U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082E0AtanArgument_exact : q11EdgeS004G010082E0U / q11EdgeS004G010082Y = q11EdgeS004G010082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G010082E0U = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186797065192630280729 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (186797065192630280729 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082E0U / q11EdgeS004G010082Y) = N3.frac (186797065192630280729) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082E0AtanArgument = N3.frac (186797065192630280729) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (186797065192630280729 : Int) * 57281789493750000000 = (186797065192630280729 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082E0U / q11EdgeS004G010082Y) = q11EdgeS004G010082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082E0LogK : Int := 2
def q11EdgeS004G010082E0LogDown : Rat := ((1414371057209 : Rat) / 1099511627776)
def q11EdgeS004G010082E0LogUp : Rat := ((707185528605 : Rat) / 549755813888)
def q11EdgeS004G010082E0LogY : Rat := ((314859429433 : Rat) / 2513882684985)
theorem q11EdgeS004G010082E0LogK_exact : logRed q11EdgeS004G010082E0LogArgument = q11EdgeS004G010082E0LogK := by
  have hBridge1 : q11EdgeS004G010082E0LogArgument = N3.frac (38174346972186055059002008323733348771441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-634314973063206122749688220641660521839 : Int) * 38174346972186055059002008323733348771441 + (3263837203321482384501789415213346099104 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082E0LogArgument.num = (38174346972186055059002008323733348771441 : Int) ∧ q11EdgeS004G010082E0LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-634314973063206122749688220641660521839) (3263837203321482384501789415213346099104) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38174346972186055059002008323733348771441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38174346972186055059002008323733348771441 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38174346972186055059002008323733348771441 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38174346972186055059002008323733348771441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (38174346972186055059002008323733348771441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082E0LogArgument / pow2z (2 : Int)) = N3.frac (38174346972186055059002008323733348771441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29676185867022349738781859204744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29676185867022349738781859204744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (38174346972186055059002008323733348771441 : Int) * 3 ≤ (4 : Int) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4181702551531233778121411847776353685677 rfl
  have hBridge42 : (q11EdgeS004G010082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29676185867022349738781859204744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29676185867022349738781859204744099999999 rfl
  have hInt45 : (2 : Int) * 29676185867022349738781859204744100000000 ≤ (38174346972186055059002008323733348771441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55170669182513465699442306561711846314323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G010082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38174346972186055059002008323733348771441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G010082E0LogDown_exact : rdn (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK) = q11EdgeS004G010082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G010082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogArgument = N3.frac (38174346972186055059002008323733348771441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38174346972186055059002008323733348771441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (38174346972186055059002008323733348771441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK) = N3.frac (38174346972186055059002008323733348771441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29676185867022349738781859204744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1414371057209 : Int) * 29676185867022349738781859204744100000000 ≤ (38174346972186055059002008323733348771441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2921306179014702836654775757406791145216 rfl
  have hInt18 : (38174346972186055059002008323733348771441 : Int) * 1099511627776 < ((1414371057209 : Int)+1) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26754879688007646902127083447337308854783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK)) = N3.frac (1414371057209) 1099511627776 := root129_rdn_cert (1414371057209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082E0LogDown = N3.frac (1414371057209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1414371057209 : Int) * 1099511627776 = (1414371057209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK)) = q11EdgeS004G010082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082E0LogUp_exact : rup (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK) = q11EdgeS004G010082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G010082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogArgument = N3.frac (38174346972186055059002008323733348771441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38174346972186055059002008323733348771441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (38174346972186055059002008323733348771441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK) = N3.frac (38174346972186055059002008323733348771441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29676185867022349738781859204744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1414371057210 : Int)-1) * 29676185867022349738781859204744100000000 < (38174346972186055059002008323733348771441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2921306179014702836654775757406791145215 rfl
  have hInt18 : (38174346972186055059002008323733348771441 : Int) * 1099511627776 ≤ (1414371057210 : Int) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26754879688007646902127083447337308854784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK)) = N3.frac (1414371057210) 1099511627776 := root129_rup_cert (1414371057210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082E0LogUp = N3.frac (707185528605) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1414371057210 : Int) * 549755813888 = (707185528605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082E0LogArgument / pow2z q11EdgeS004G010082E0LogK)) = q11EdgeS004G010082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082E0LogY_exact : logCoordinate q11EdgeS004G010082E0LogDown = q11EdgeS004G010082E0LogY := by
  have hBridge1 : q11EdgeS004G010082E0LogDown = N3.frac (1414371057209) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1414371057209 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (314859429433 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082E0LogDown - (1 : Rat)) = N3.frac (314859429433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1414371057209 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2513882684985 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082E0LogDown + (1 : Rat)) = N3.frac (2513882684985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314859429433 : Int) * 1099511627776 * (2513882684985 : Int) = (314859429433 : Int) * 1099511627776 * (2513882684985 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082E0LogDown - (1 : Rat)) / (q11EdgeS004G010082E0LogDown + (1 : Rat))) = N3.frac (314859429433) (2513882684985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082E0LogDown = ((q11EdgeS004G010082E0LogDown - (1 : Rat)) / (q11EdgeS004G010082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082E0LogDown = N3.frac (314859429433) (2513882684985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt23 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314859429433 : Int) * 2513882684985 = (314859429433 : Int) * 2513882684985 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082E0LogDown = q11EdgeS004G010082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082E0LogH0 : Rat := ((37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908 : Rat) / 36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625)
def q11EdgeS004G010082E0LogH1 : Rat := ((1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747 : Rat) / 5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625)
def q11EdgeS004G010082E0LogH2 : Rat := ((187184627334513731551700117270445998948046032181768979634351332508102519648 : Rat) / 925425517359250998531614036226415095559554117970590318328637820753135515625)
def q11EdgeS004G010082E0LogH3 : Rat := ((21178120100810775395887427273619110716951894894907 : Rat) / 146437213779994941684990146391177058885970842685625)
def q11EdgeS004G010082E0LogH4 : Rat := ((2607699845750636627750588 : Rat) / 23171889230847106729650825)
def q11EdgeS004G010082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082E0LogP1 : Rat := ((99136460302874306701489 : Rat) / 6319606153867392744450225)
def q11EdgeS004G010082E0LogP2 : Rat := ((9828037761383373274412638037787624575354817121 : Rat) / 39937421939998620459542767197593743332537502550625)
def q11EdgeS004G010082E0LogP3 : Rat := ((974316875386532452498920675949347770428255426462069575020868333393169 : Rat) / 252388777461613908690440191698113207879878395810160995907810314750855140625)
def q11EdgeS004G010082E0LogP4 : Rat := ((96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641 : Rat) / 1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625)
def q11EdgeS004G010082E0LogP5 : Rat := ((9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449 : Rat) / 10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625)
def q11EdgeS004G010082E0LogP6 : Rat := ((949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561 : Rat) / 63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625)
theorem q11EdgeS004G010082E0LogH6_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 6 0 = q11EdgeS004G010082E0LogH6 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082E0LogH5_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 5 1 = q11EdgeS004G010082E0LogH5 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99136460302874306701489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6319606153867392744450225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH6)) = q11EdgeS004G010082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 5 0 q11EdgeS004G010082E0LogH6 q11EdgeS004G010082E0LogH5 q11EdgeS004G010082E0LogH6_exact hBridge32
theorem q11EdgeS004G010082E0LogH4_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 4 2 = q11EdgeS004G010082E0LogH4 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH4 = N3.frac (2607699845750636627750588) (23171889230847106729650825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69515667692541320188952475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99136460302874306701489 : Int) * (1 : Int) * (69515667692541320188952475 : Int) = (99136460302874306701489 : Int) * 6319606153867392744450225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH5) = N3.frac (99136460302874306701489) (69515667692541320188952475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69515667692541320188952475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23171889230847106729650825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69515667692541320188952475 + (99136460302874306701489 : Int) * 9) * (23171889230847106729650825 : Int) = (2607699845750636627750588 : Int) * 9 * 69515667692541320188952475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH5)) = N3.frac (2607699845750636627750588) (23171889230847106729650825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23171889230847106729650825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23171889230847106729650825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2607699845750636627750588 : Int) * 23171889230847106729650825 = (2607699845750636627750588 : Int) * 23171889230847106729650825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH5)) = q11EdgeS004G010082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 4 1 q11EdgeS004G010082E0LogH5 q11EdgeS004G010082E0LogH4 q11EdgeS004G010082E0LogH5_exact hBridge32
theorem q11EdgeS004G010082E0LogH3_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 3 3 = q11EdgeS004G010082E0LogH3 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH3 = N3.frac (21178120100810775395887427273619110716951894894907) (146437213779994941684990146391177058885970842685625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E0LogH4 = N3.frac (2607699845750636627750588) (23171889230847106729650825) := rfl
  have hInt19 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23171889230847106729650825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146437213779994941684990146391177058885970842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99136460302874306701489 : Int) * (2607699845750636627750588 : Int) * (146437213779994941684990146391177058885970842685625 : Int) = (258518132240069440888834932022388018956060225532 : Int) * 6319606153867392744450225 * 23171889230847106729650825 := rfl
  have hBridge23 : ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH4) = N3.frac (258518132240069440888834932022388018956060225532) (146437213779994941684990146391177058885970842685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146437213779994941684990146391177058885970842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146437213779994941684990146391177058885970842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146437213779994941684990146391177058885970842685625 + (258518132240069440888834932022388018956060225532 : Int) * 7) * (146437213779994941684990146391177058885970842685625 : Int) = (21178120100810775395887427273619110716951894894907 : Int) * 7 * 146437213779994941684990146391177058885970842685625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH4)) = N3.frac (21178120100810775395887427273619110716951894894907) (146437213779994941684990146391177058885970842685625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146437213779994941684990146391177058885970842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146437213779994941684990146391177058885970842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21178120100810775395887427273619110716951894894907 : Int) * 146437213779994941684990146391177058885970842685625 = (21178120100810775395887427273619110716951894894907 : Int) * 146437213779994941684990146391177058885970842685625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH4)) = q11EdgeS004G010082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 3 2 q11EdgeS004G010082E0LogH4 q11EdgeS004G010082E0LogH3 q11EdgeS004G010082E0LogH4_exact hBridge32
theorem q11EdgeS004G010082E0LogH2_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 2 4 = q11EdgeS004G010082E0LogH2 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH2 = N3.frac (187184627334513731551700117270445998948046032181768979634351332508102519648) (925425517359250998531614036226415095559554117970590318328637820753135515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E0LogH3 = N3.frac (21178120100810775395887427273619110716951894894907) (146437213779994941684990146391177058885970842685625) := rfl
  have hInt19 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146437213779994941684990146391177058885970842685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99136460302874306701489 : Int) * (21178120100810775395887427273619110716951894894907 : Int) * (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) = (2099523862663531845377310025162979836135208587650915968623768357475416523 : Int) * 6319606153867392744450225 * 146437213779994941684990146391177058885970842685625 := rfl
  have hBridge23 : ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH3) = N3.frac (2099523862663531845377310025162979836135208587650915968623768357475416523) (925425517359250998531614036226415095559554117970590318328637820753135515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 925425517359250998531614036226415095559554117970590318328637820753135515625 + (2099523862663531845377310025162979836135208587650915968623768357475416523 : Int) * 5) * (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) = (187184627334513731551700117270445998948046032181768979634351332508102519648 : Int) * 5 * 925425517359250998531614036226415095559554117970590318328637820753135515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH3)) = N3.frac (187184627334513731551700117270445998948046032181768979634351332508102519648) (925425517359250998531614036226415095559554117970590318328637820753135515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187184627334513731551700117270445998948046032181768979634351332508102519648 : Int) * 925425517359250998531614036226415095559554117970590318328637820753135515625 = (187184627334513731551700117270445998948046032181768979634351332508102519648 : Int) * 925425517359250998531614036226415095559554117970590318328637820753135515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH3)) = q11EdgeS004G010082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 2 3 q11EdgeS004G010082E0LogH3 q11EdgeS004G010082E0LogH2 q11EdgeS004G010082E0LogH3_exact hBridge32
theorem q11EdgeS004G010082E0LogH1_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 1 5 = q11EdgeS004G010082E0LogH1 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH1 = N3.frac (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747) (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E0LogH2 = N3.frac (187184627334513731551700117270445998948046032181768979634351332508102519648) (925425517359250998531614036226415095559554117970590318328637820753135515625) := rfl
  have hInt19 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (925425517359250998531614036226415095559554117970590318328637820753135515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99136460302874306701489 : Int) * (187184627334513731551700117270445998948046032181768979634351332508102519648 : Int) * (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) = (18556821377056341396543289943229058127748517353340718587934494129375438463271437985015692693355872 : Int) * 6319606153867392744450225 * 925425517359250998531614036226415095559554117970590318328637820753135515625 := rfl
  have hBridge23 : ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH2) = N3.frac (18556821377056341396543289943229058127748517353340718587934494129375438463271437985015692693355872) (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 + (18556821377056341396543289943229058127748517353340718587934494129375438463271437985015692693355872 : Int) * 3) * (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) = (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747 : Int) * 3 * 5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH2)) = N3.frac (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747) (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747 : Int) * 5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 = (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747 : Int) * 5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH2)) = q11EdgeS004G010082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 1 4 q11EdgeS004G010082E0LogH2 q11EdgeS004G010082E0LogH1 q11EdgeS004G010082E0LogH2_exact hBridge32
theorem q11EdgeS004G010082E0LogH0_exact : hsum (q11EdgeS004G010082E0LogY ^ 2) 0 6 = q11EdgeS004G010082E0LogH0 := by
  have hBridge1 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt2 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge6 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge8 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082E0LogH0 = N3.frac (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908) (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082E0LogH1 = N3.frac (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747) (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625) := rfl
  have hInt19 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99136460302874306701489 : Int) * (1967998419526869108422640653047150121286242752801304734239000676935457431057048426310150380200777747 : Int) * (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) = (195100397193544835196203351077012602590220900541155327266885190745971123072629061119682657142615975767183400839531962965283 : Int) * 6319606153867392744450225 * 5848324794449438301078292089311763189475482706343892046953198548418245977781330964975404062522265625 := rfl
  have hBridge23 : ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH1) = N3.frac (195100397193544835196203351077012602590220900541155327266885190745971123072629061119682657142615975767183400839531962965283) (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 + (195100397193544835196203351077012602590220900541155327266885190745971123072629061119682657142615975767183400839531962965283 : Int) * 1) * (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) = (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908 : Int) * 1 * 36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH1)) = N3.frac (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908) (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908 : Int) * 36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 = (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908 : Int) * 36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082E0LogY ^ 2) * q11EdgeS004G010082E0LogH1)) = q11EdgeS004G010082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 0 5 q11EdgeS004G010082E0LogH1 q11EdgeS004G010082E0LogH0 q11EdgeS004G010082E0LogH1_exact hBridge32
theorem q11EdgeS004G010082E0LogP0_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082E0LogP0 := by
  have hBridge1 : q11EdgeS004G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082E0LogP1_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082E0LogP1 := by
  have hBridge1 : q11EdgeS004G010082E0LogP1 = N3.frac (99136460302874306701489) (6319606153867392744450225) := rfl
  have hBridge2 : q11EdgeS004G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt4 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge8 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge10 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99136460302874306701489 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 1 * 6319606153867392744450225 := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogP0 * (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99136460302874306701489 : Int) * 6319606153867392744450225 = (99136460302874306701489 : Int) * 6319606153867392744450225 := rfl
  have hBridge19 : (q11EdgeS004G010082E0LogP0 * (q11EdgeS004G010082E0LogY ^ 2)) = q11EdgeS004G010082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 0 q11EdgeS004G010082E0LogP0 q11EdgeS004G010082E0LogP1 q11EdgeS004G010082E0LogP0_exact hBridge19
theorem q11EdgeS004G010082E0LogP2_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082E0LogP2 := by
  have hBridge1 : q11EdgeS004G010082E0LogP2 = N3.frac (9828037761383373274412638037787624575354817121) (39937421939998620459542767197593743332537502550625) := rfl
  have hBridge2 : q11EdgeS004G010082E0LogP1 = N3.frac (99136460302874306701489) (6319606153867392744450225) := rfl
  have hBridge3 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt4 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge8 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge10 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge9.trans hBridge8
  have hInt11 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39937421939998620459542767197593743332537502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99136460302874306701489 : Int) * (99136460302874306701489 : Int) * (39937421939998620459542767197593743332537502550625 : Int) = (9828037761383373274412638037787624575354817121 : Int) * 6319606153867392744450225 * 6319606153867392744450225 := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogP1 * (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (9828037761383373274412638037787624575354817121) (39937421939998620459542767197593743332537502550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39937421939998620459542767197593743332537502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39937421939998620459542767197593743332537502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9828037761383373274412638037787624575354817121 : Int) * 39937421939998620459542767197593743332537502550625 = (9828037761383373274412638037787624575354817121 : Int) * 39937421939998620459542767197593743332537502550625 := rfl
  have hBridge19 : (q11EdgeS004G010082E0LogP1 * (q11EdgeS004G010082E0LogY ^ 2)) = q11EdgeS004G010082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 1 q11EdgeS004G010082E0LogP1 q11EdgeS004G010082E0LogP2 q11EdgeS004G010082E0LogP1_exact hBridge19
theorem q11EdgeS004G010082E0LogP3_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082E0LogP3 := by
  have hBridge1 : q11EdgeS004G010082E0LogP3 = N3.frac (974316875386532452498920675949347770428255426462069575020868333393169) (252388777461613908690440191698113207879878395810160995907810314750855140625) := rfl
  have hBridge2 : q11EdgeS004G010082E0LogP2 = N3.frac (9828037761383373274412638037787624575354817121) (39937421939998620459542767197593743332537502550625) := rfl
  have hBridge3 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt4 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge8 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge10 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge9.trans hBridge8
  have hInt11 : (39937421939998620459542767197593743332537502550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252388777461613908690440191698113207879878395810160995907810314750855140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9828037761383373274412638037787624575354817121 : Int) * (99136460302874306701489 : Int) * (252388777461613908690440191698113207879878395810160995907810314750855140625 : Int) = (974316875386532452498920675949347770428255426462069575020868333393169 : Int) * 39937421939998620459542767197593743332537502550625 * 6319606153867392744450225 := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogP2 * (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (974316875386532452498920675949347770428255426462069575020868333393169) (252388777461613908690440191698113207879878395810160995907810314750855140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252388777461613908690440191698113207879878395810160995907810314750855140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252388777461613908690440191698113207879878395810160995907810314750855140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (974316875386532452498920675949347770428255426462069575020868333393169 : Int) * 252388777461613908690440191698113207879878395810160995907810314750855140625 = (974316875386532452498920675949347770428255426462069575020868333393169 : Int) * 252388777461613908690440191698113207879878395810160995907810314750855140625 := rfl
  have hBridge19 : (q11EdgeS004G010082E0LogP2 * (q11EdgeS004G010082E0LogY ^ 2)) = q11EdgeS004G010082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 2 q11EdgeS004G010082E0LogP2 q11EdgeS004G010082E0LogP3 q11EdgeS004G010082E0LogP2_exact hBridge19
theorem q11EdgeS004G010082E0LogP4_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082E0LogP4 := by
  have hBridge1 : q11EdgeS004G010082E0LogP4 = N3.frac (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641) (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625) := rfl
  have hBridge2 : q11EdgeS004G010082E0LogP3 = N3.frac (974316875386532452498920675949347770428255426462069575020868333393169) (252388777461613908690440191698113207879878395810160995907810314750855140625) := rfl
  have hBridge3 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt4 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge8 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge10 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge9.trans hBridge8
  have hInt11 : (252388777461613908690440191698113207879878395810160995907810314750855140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (974316875386532452498920675949347770428255426462069575020868333393169 : Int) * (99136460302874306701489 : Int) * (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 : Int) = (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641 : Int) * 252388777461613908690440191698113207879878395810160995907810314750855140625 * 6319606153867392744450225 := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogP3 * (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641) (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641 : Int) * 1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 = (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641 : Int) * 1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 := rfl
  have hBridge19 : (q11EdgeS004G010082E0LogP3 * (q11EdgeS004G010082E0LogY ^ 2)) = q11EdgeS004G010082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 3 q11EdgeS004G010082E0LogP3 q11EdgeS004G010082E0LogP4 q11EdgeS004G010082E0LogP3_exact hBridge19
theorem q11EdgeS004G010082E0LogP5_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082E0LogP5 := by
  have hBridge1 : q11EdgeS004G010082E0LogP5 = N3.frac (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449) (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625) := rfl
  have hBridge2 : q11EdgeS004G010082E0LogP4 = N3.frac (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641) (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625) := rfl
  have hBridge3 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt4 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge8 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge10 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge9.trans hBridge8
  have hInt11 : (1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96590326239177507156118218529537306317374890127377105151653141410309718947386592339354728641 : Int) * (99136460302874306701489 : Int) * (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 : Int) = (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449 : Int) * 1594997671213483173021352387994117233493313465366516012805417785932248903031272081356928380687890625 * 6319606153867392744450225 := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogP4 * (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449) (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449 : Int) * 10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 = (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449 : Int) * 10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 := rfl
  have hBridge19 : (q11EdgeS004G010082E0LogP4 * (q11EdgeS004G010082E0LogY ^ 2)) = q11EdgeS004G010082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 4 q11EdgeS004G010082E0LogP4 q11EdgeS004G010082E0LogP5 q11EdgeS004G010082E0LogP4_exact hBridge19
theorem q11EdgeS004G010082E0LogP6_exact : (q11EdgeS004G010082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082E0LogP6 := by
  have hBridge1 : q11EdgeS004G010082E0LogP6 = N3.frac (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561) (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625) := rfl
  have hBridge2 : q11EdgeS004G010082E0LogP5 = N3.frac (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449) (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625) := rfl
  have hBridge3 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hInt4 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge8 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge10 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge9.trans hBridge8
  have hInt11 : (10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9575623042851899464843756380438463394768348250168046350207242210957121113134260902008265584899604058502807385646449 : Int) * (99136460302874306701489 : Int) * (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 : Int) = (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561 : Int) * 10079757098404888644213282957315774676574389841990092298524083376724947151995424593522992954601551790706284761985830556640625 * 6319606153867392744450225 := rfl
  have hBridge15 : (q11EdgeS004G010082E0LogP5 * (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561) (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561 : Int) * 63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 = (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561 : Int) * 63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 := rfl
  have hBridge19 : (q11EdgeS004G010082E0LogP5 * (q11EdgeS004G010082E0LogY ^ 2)) = q11EdgeS004G010082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0LogY ^ 2) 5 q11EdgeS004G010082E0LogP5 q11EdgeS004G010082E0LogP6 q11EdgeS004G010082E0LogP5_exact hBridge19
def q11EdgeS004G010082E0LogPositive : QI := ⟨((900562257921 : Rat) / 549755813888), ((450281128963 : Rat) / 274877906944)⟩
theorem q11EdgeS004G010082E0LogPositive_exact : logPos q11EdgeS004G010082E0LogArgument q11EdgeS004G010082E0LogK = q11EdgeS004G010082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082E0LogArgument q11EdgeS004G010082E0LogK q11EdgeS004G010082E0LogDown q11EdgeS004G010082E0LogUp q11EdgeS004G010082E0LogY q11EdgeS004G010082E0LogH0 q11EdgeS004G010082E0LogP6 q11EdgeS004G010082E0LogPositive
    q11EdgeS004G010082E0LogDown_exact q11EdgeS004G010082E0LogUp_exact q11EdgeS004G010082E0LogY_exact q11EdgeS004G010082E0LogH0_exact q11EdgeS004G010082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E0LogDown = N3.frac (1414371057209) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082E0LogUp = N3.frac (707185528605) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082E0LogY = N3.frac (314859429433) (2513882684985) := rfl
  have hBridge7 : q11EdgeS004G010082E0LogH0 = N3.frac (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908) (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625) := rfl
  have hBridge8 : q11EdgeS004G010082E0LogP6 = N3.frac (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561) (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1414371057209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414371057208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2513882684985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513882684984 rfl
  have hInt15 : (0 : Int) * 2513882684985 ≤ (314859429433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314859429433 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G010082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314859429433 : Int) * (37154209758011469863978240861234853083362983654504827088521857572070777347055852570703990157348305875023560861454244003980908 : Int) * (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) = (11698353285441492402041863037095452369641249818289895057236314658491495631786787162795224632079135480059080178269433229729790073505265164 : Int) * 2513882684985 * 36959109360817925028782037510157840480772762753963671761254972381324806223983223509584307500205689899256377460614712041015625 := rfl
  have hBridge21 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0) = N3.frac (11698353285441492402041863037095452369641249818289895057236314658491495631786787162795224632079135480059080178269433229729790073505265164) (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11698353285441492402041863037095452369641249818289895057236314658491495631786787162795224632079135480059080178269433229729790073505265164 : Int) * (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) = (23396706570882984804083726074190904739282499636579790114472629316982991263573574325590449264158270960118160356538866459459580147010530328 : Int) * 1 * 92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) = N3.frac (23396706570882984804083726074190904739282499636579790114472629316982991263573574325590449264158270960118160356538866459459580147010530328) (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (160134565823661040012811499735265097339677741762351850963107337160304284183348600674548687898730855107678852936478878507124986042879344903537057912630220947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314859429433 : Int) * (949293373662975807559076004562542724649069961523119275644081526513846305925461914762093028876903192940629100054303302804958452389135862561 : Int) * (160134565823661040012811499735265097339677741762351850963107337160304284183348600674548687898730855107678852936478878507124986042879344903537057912630220947265625 : Int) = (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * 2513882684985 * 63700094988568068934227143845130746225476588998318352233720927372476054145675354570785715968003749883499002335000116977276522272374254702988525390625 := rfl
  have hBridge31 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) = N3.frac (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913) (160134565823661040012811499735265097339677741762351850963107337160304284183348600674548687898730855107678852936478878507124986042879344903537057912630220947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2513882684985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (314859429433 : Int) * (314859429433 : Int) * (6319606153867392744450225 : Int) = (99136460302874306701489 : Int) * 2513882684985 * 2513882684985 := rfl
  have hBridge36 : (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) = N3.frac (99136460302874306701489) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G010082E0LogY ^ 2) = (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogY) := pow_two q11EdgeS004G010082E0LogY
  have hBridge38 : (q11EdgeS004G010082E0LogY ^ 2) = N3.frac (99136460302874306701489) (6319606153867392744450225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6319606153867392744450225 - (99136460302874306701489 : Int) * 1) * (6319606153867392744450225 : Int) = (6220469693564518437748736 : Int) * 1 * 6319606153867392744450225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2)) = N3.frac (6220469693564518437748736) (6319606153867392744450225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (160134565823661040012811499735265097339677741762351850963107337160304284183348600674548687898730855107678852936478878507124986042879344903537057912630220947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6319606153867392744450225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (157622514654431087781689286923717880864385645844845711537463045211691670191102770716951878478595313829424775744233616457226207501297893740422029220249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6220469693564518437748736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * 6319606153867392744450225 * (157622514654431087781689286923717880864385645844845711537463045211691670191102770716951878478595313829424775744233616457226207501297893740422029220249600000000000 : Int) = (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * 160134565823661040012811499735265097339677741762351850963107337160304284183348600674548687898730855107678852936478878507124986042879344903537057912630220947265625 * (6220469693564518437748736 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))) = N3.frac (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913) (157622514654431087781689286923717880864385645844845711537463045211691670191102770716951878478595313829424775744233616457226207501297893740422029220249600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (157622514654431087781689286923717880864385645844845711537463045211691670191102770716951878478595313829424775744233616457226207501297893740422029220249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) = (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * 1 * 157622514654431087781689286923717880864385645844845711537463045211691670191102770716951878478595313829424775744233616457226207501297893740422029220249600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2)))) = N3.frac (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913) (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G010082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G010082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G010082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((707185528605 : Int) * 1099511627776 - (1414371057209 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G010082E0LogUp - q11EdgeS004G010082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1414371057209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1414371057209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1414371057209 : Int) = (1 : Int) * 1099511627776 * (1414371057209 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G010082E0LogUp - q11EdgeS004G010082E0LogDown) / q11EdgeS004G010082E0LogDown) = N3.frac (1) (1414371057209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((23396706570882984804083726074190904739282499636579790114472629316982991263573574325590449264158270960118160356538866459459580147010530328 : Int) * 78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 - (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * 92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625) * (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) = (19846159656982847229782512694572948447730804292528192565471345601244163809341685827268793858690037835764507748793459458980041156281978701902653119570088929978279 : Int) * 92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 * 78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) = N3.frac (19846159656982847229782512694572948447730804292528192565471345601244163809341685827268793858690037835764507748793459458980041156281978701902653119570088929978279) (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G010082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19846159656982847229782512694572948447730804292528192565471345601244163809341685827268793858690037835764507748793459458980041156281978701902653119570088929978279 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000) * (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 : Int) = (1260759387524125175480995408593562193338974394716657020810183906888779488965413915733096905189264614254313752849461593561901428989998947196206349834323229472675356581743 : Int) * 78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogK : Rat) * L2.lo)) = N3.frac (1260759387524125175480995408593562193338974394716657020810183906888779488965413915733096905189264614254313752849461593561901428989998947196206349834323229472675356581743) (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1432931951403918979833538972033798916948960416771324650340573138288106092646388824699562531623593762085679779493032876883874613648162670367472992911360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((23396706570882984804083726074190904739282499636579790114472629316982991263573574325590449264158270960118160356538866459459580147010530328 : Int) * 78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 + (298893969996052232004933079237243507046691393239268598767699763021485309457945705508964291009048532121262391887174207237496646802514013373874766157913 : Int) * 92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625) * (1432931951403918979833538972033798916948960416771324650340573138288106092646388824699562531623593762085679779493032876883874613648162670367472992911360000000000 : Int) = (360839266501466093995902130156051174658278023756755915489997869068719333370630117203357913994690298505138269327926986231897992195581309009230566296687972041711 : Int) * 92910865074627212527071021860374576238954356099590598118332873863146823141731785217869173819838953163716916325574748394260968821337890625 * 78811257327215543890844643461858940432192822922422855768731522605845835095551385358475939239297656914712387872116808228613103750648946870211014610124800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) = N3.frac (360839266501466093995902130156051174658278023756755915489997869068719333370630117203357913994690298505138269327926986231897992195581309009230566296687972041711) (1432931951403918979833538972033798916948960416771324650340573138288106092646388824699562531623593762085679779493032876883874613648162670367472992911360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1432931951403918979833538972033798916948960416771324650340573138288106092646388824699562531623593762085679779493032876883874613648162670367472992911360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1414371057209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15762251465443108778168928692371788086438564584484571153746304521169167019110277071695187847859531382942477574423361645722620750129789374042202922024960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((360839266501466093995902130156051174658278023756755915489997869068719333370630117203357913994690298505138269327926986231897992195581309009230566296687972041711 : Int) * 1414371057209 + (1 : Int) * 1432931951403918979833538972033798916948960416771324650340573138288106092646388824699562531623593762085679779493032876883874613648162670367472992911360000000000) * (15762251465443108778168928692371788086438564584484571153746304521169167019110277071695187847859531382942477574423361645722620750129789374042202922024960000000000 : Int) = (3969231931527271387754517577988783869355013911882160043046183121163651607528787360033691457743829401750215152915037962553597901102565546742840811981007692458821 : Int) * 1432931951403918979833538972033798916948960416771324650340573138288106092646388824699562531623593762085679779493032876883874613648162670367472992911360000000000 * 1414371057209 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogUp - q11EdgeS004G010082E0LogDown) / q11EdgeS004G010082E0LogDown)) = N3.frac (3969231931527271387754517577988783869355013911882160043046183121163651607528787360033691457743829401750215152915037962553597901102565546742840811981007692458821) (15762251465443108778168928692371788086438564584484571153746304521169167019110277071695187847859531382942477574423361645722620750129789374042202922024960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G010082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15762251465443108778168928692371788086438564584484571153746304521169167019110277071695187847859531382942477574423361645722620750129789374042202922024960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3969231931527271387754517577988783869355013911882160043046183121163651607528787360033691457743829401750215152915037962553597901102565546742840811981007692458821 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15762251465443108778168928692371788086438564584484571153746304521169167019110277071695187847859531382942477574423361645722620750129789374042202922024960000000000) * (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 : Int) = (1260759387530507106234390894043029009616571607156171918570183473787401949315411122941215607339852621517043439316847586409727338413583738683206126668661583242755903742097 : Int) * 15762251465443108778168928692371788086438564584484571153746304521169167019110277071695187847859531382942477574423361645722620750129789374042202922024960000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogUp - q11EdgeS004G010082E0LogDown) / q11EdgeS004G010082E0LogDown)) + ((q11EdgeS004G010082E0LogK : Rat) * L2.hi)) = N3.frac (1260759387530507106234390894043029009616571607156171918570183473787401949315411122941215607339852621517043439316847586409727338413583738683206126668661583242755903742097) (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1801124515842 : Int) * 769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 ≤ (1260759387524125175480995408593562193338974394716657020810183906888779488965413915733096905189264614254313752849461593561901428989998947196206349834323229472675356581743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 559093120773528974241789124924494709560488786756744484935941489713755338676977771784147587786415840509691111980828568714972695719352243122686570046459428793481133293568 rfl
  have hInt114 : (1260759387524125175480995408593562193338974394716657020810183906888779488965413915733096905189264614254313752849461593561901428989998947196206349834323229472675356581743 : Int) * 1099511627776 < ((1801124515842 : Int)+1) * 769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210548064062560321567240596382721505597644249595041215930577285733957894678016225857219006347350340298047050832812136642577145595578878656717869505540571206518866706431 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogK : Rat) * L2.lo))) = N3.frac (1801124515842) 1099511627776 := root129_rdn_cert (1801124515842 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1801124515852 : Int)-1) * 769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 < (1260759387530507106234390894043029009616571607156171918570183473787401949315411122941215607339852621517043439316847586409727338413583738683206126668661583242755903742097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649329528268309557593503789836792904588392639490013158896661862183784212934586397233379981570547878073739778473021753490276096913644316780146259767868283707042165686271 rfl
  have hInt118 : (1260759387530507106234390894043029009616571607156171918570183473787401949315411122941215607339852621517043439316847586409727338413583738683206126668661583242755903742097 : Int) * 1099511627776 ≤ (1801124515852 : Int) * 769641184836089295809029721307216215158133036351785700866518775447713233354993997641366594133766180807738162813640705357549841314931121779404439552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120311656567779738215525931470423310569740396861772541969856913263929020420407600407986612563218302733998384340618951867273744401286804999258179784131716292957834313728 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogUp - q11EdgeS004G010082E0LogDown) / q11EdgeS004G010082E0LogDown)) + ((q11EdgeS004G010082E0LogK : Rat) * L2.hi))) = N3.frac (1801124515852) 1099511627776 := root129_rup_cert (1801124515852 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G010082E0LogPositive.lo = N3.frac (900562257921) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G010082E0LogPositive.hi = N3.frac (450281128963) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1801124515842 : Int) * 549755813888 = (900562257921 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogK : Rat) * L2.lo))) = q11EdgeS004G010082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1801124515852 : Int) * 274877906944 = (450281128963 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082E0LogY * q11EdgeS004G010082E0LogP6) / ((1 : Rat) - (q11EdgeS004G010082E0LogY ^ 2))))) + ((q11EdgeS004G010082E0LogUp - q11EdgeS004G010082E0LogDown) / q11EdgeS004G010082E0LogDown)) + ((q11EdgeS004G010082E0LogK : Rat) * L2.hi))) = q11EdgeS004G010082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G010082E0LogValue : QI := ⟨((900562257921 : Rat) / 549755813888), ((450281128963 : Rat) / 274877906944)⟩
theorem q11EdgeS004G010082E0LogValue_exact : logI q11EdgeS004G010082E0LogArgument = q11EdgeS004G010082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082E0LogArgument q11EdgeS004G010082E0LogK q11EdgeS004G010082E0LogPositive q11EdgeS004G010082E0LogValue q11EdgeS004G010082E0LogK_exact q11EdgeS004G010082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E0LogArgument = N3.frac (38174346972186055059002008323733348771441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (38174346972186055059002008323733348771441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38174346972186055059002008323733348771440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082E0LogPositive.lo = N3.frac (900562257921) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G010082E0LogPositive.hi = N3.frac (450281128963) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G010082E0LogValue.lo = N3.frac (900562257921) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G010082E0LogValue.hi = N3.frac (450281128963) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (900562257921 : Int) * 549755813888 = (900562257921 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G010082E0LogPositive.lo = q11EdgeS004G010082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (450281128963 : Int) * 274877906944 = (450281128963 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G010082E0LogPositive.hi = q11EdgeS004G010082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082E0AtanMagnitude : Rat := ((186797065192630280729 : Rat) / 57281789493750000000)
def q11EdgeS004G010082E0AtanReduced : Rat := ((57281789493750000000 : Rat) / 186797065192630280729)
def q11EdgeS004G010082E0AtanRatio : Rat := ((42330092782369719271 : Rat) / 804470050264271122916)
def q11EdgeS004G010082E0AtanDown : Rat := ((14463692341 : Rat) / 274877906944)
def q11EdgeS004G010082E0AtanUp : Rat := ((57854769365 : Rat) / 1099511627776)
def q11EdgeS004G010082E0AtanIndex : Nat := 1
theorem q11EdgeS004G010082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082E0AtanArgument = q11EdgeS004G010082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082E0AtanArgument = N3.frac (186797065192630280729) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (186797065192630280729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186797065192630280729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082E0AtanMagnitude = N3.frac (186797065192630280729) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186797065192630280729 : Int) * 57281789493750000000 = (186797065192630280729 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082E0AtanArgument = q11EdgeS004G010082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082E0AtanMagnitude = q11EdgeS004G010082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G010082E0AtanMagnitude = N3.frac (186797065192630280729) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (186797065192630280729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129515275698880280728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (186797065192630280729 : Int) = (57281789493750000000 : Int) * 1 * (186797065192630280729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082E0AtanMagnitude) = N3.frac (57281789493750000000) (186797065192630280729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082E0AtanReduced = N3.frac (57281789493750000000) (186797065192630280729) := rfl
  have hInt14 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 186797065192630280729 = (57281789493750000000 : Int) * 186797065192630280729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082E0AtanMagnitude) = q11EdgeS004G010082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082E0AtanIndex_exact : atIdx q11EdgeS004G010082E0AtanReduced = q11EdgeS004G010082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G010082E0AtanReduced = N3.frac (57281789493750000000) (186797065192630280729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (186797065192630280729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186797065192630280728 rfl
  have hInt12 : (1 : Int) * 186797065192630280729 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271457250757369719271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (186797065192630280729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186797065192630280728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (57281789493750000000 : Int) * 8 < (3 : Int) * 186797065192630280729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102136879627890842186 rfl
  have hBridge25 : q11EdgeS004G010082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082E0AtanIndex]
theorem q11EdgeS004G010082E0AtanRatio_exact : (q11EdgeS004G010082E0AtanReduced - (q11EdgeS004G010082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082E0AtanReduced * ((q11EdgeS004G010082E0AtanIndex : Rat) / 4)) = q11EdgeS004G010082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G010082E0AtanReduced = N3.frac (57281789493750000000) (186797065192630280729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747188260770521122916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 4 - (1 : Int) * 186797065192630280729) * (747188260770521122916 : Int) = (42330092782369719271 : Int) * 186797065192630280729 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082E0AtanReduced - ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (42330092782369719271) (747188260770521122916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (1 : Int) * (186797065192630280729 : Int) = (14320447373437500000 : Int) * 186797065192630280729 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082E0AtanReduced * ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (14320447373437500000) (186797065192630280729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 186797065192630280729 + (14320447373437500000 : Int) * 1) * (186797065192630280729 : Int) = (201117512566067780729 : Int) * 1 * 186797065192630280729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082E0AtanReduced * ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (201117512566067780729) (186797065192630280729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (747188260770521122916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (186797065192630280729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (804470050264271122916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201117512566067780729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42330092782369719271 : Int) * 186797065192630280729 * (804470050264271122916 : Int) = (42330092782369719271 : Int) * 747188260770521122916 * (201117512566067780729 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082E0AtanReduced - ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082E0AtanReduced * ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (42330092782369719271) (804470050264271122916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082E0AtanRatio = N3.frac (42330092782369719271) (804470050264271122916) := rfl
  have hInt35 : (804470050264271122916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (804470050264271122916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (42330092782369719271 : Int) * 804470050264271122916 = (42330092782369719271 : Int) * 804470050264271122916 := rfl
  have hBridge38 : ((q11EdgeS004G010082E0AtanReduced - ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082E0AtanReduced * ((q11EdgeS004G010082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082E0AtanDown_exact : rdn q11EdgeS004G010082E0AtanRatio = q11EdgeS004G010082E0AtanDown := by
  have hBridge1 : q11EdgeS004G010082E0AtanRatio = N3.frac (42330092782369719271) (804470050264271122916) := rfl
  have hInt2 : 0 < (804470050264271122916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57854769364 : Int) * 804470050264271122916 ≤ (42330092782369719271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767545884438890925872 rfl
  have hInt4 : (42330092782369719271 : Int) * 1099511627776 < ((57854769364 : Int)+1) * 804470050264271122916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36924165825380197043 rfl
  have hBridge5 : (rdn q11EdgeS004G010082E0AtanRatio) = N3.frac (57854769364) 1099511627776 := root129_rdn_cert (57854769364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57854769364 : Int) * 274877906944 = (14463692341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082E0AtanRatio) = q11EdgeS004G010082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082E0AtanUp_exact : rup q11EdgeS004G010082E0AtanRatio = q11EdgeS004G010082E0AtanUp := by
  have hBridge1 : q11EdgeS004G010082E0AtanRatio = N3.frac (42330092782369719271) (804470050264271122916) := rfl
  have hInt2 : 0 < (804470050264271122916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57854769365 : Int)-1) * 804470050264271122916 < (42330092782369719271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767545884438890925871 rfl
  have hInt4 : (42330092782369719271 : Int) * 1099511627776 ≤ (57854769365 : Int) * 804470050264271122916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36924165825380197044 rfl
  have hBridge5 : (rup q11EdgeS004G010082E0AtanRatio) = N3.frac (57854769365) 1099511627776 := root129_rup_cert (57854769365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082E0AtanUp = N3.frac (57854769365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57854769365 : Int) * 1099511627776 = (57854769365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082E0AtanRatio) = q11EdgeS004G010082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082E0AtanH0 : Rat := ((1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939 : Rat) / (495 * 2 ^ 380))
def q11EdgeS004G010082E0AtanH1 : Rat := ((5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901 : Rat) / (495 * 2 ^ 304))
def q11EdgeS004G010082E0AtanH2 : Rat := ((42620282078244548248186300748416329334086665539031935666817202705689419 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G010082E0AtanH3 : Rat := ((563975736480775776338669773831919709751536832015 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G010082E0AtanH4 : Rat := ((829253715419841639067967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G010082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082E0AtanP1 : Rat := ((209198396135102060281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G010082E0AtanP2 : Rat := ((43763968945499084632413585244170957798961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G010082E0AtanP3 : Rat := ((9155352111904822295179800977328493641507648510980736101168041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G010082E0AtanP4 : Rat := ((1915284977862608261732998855514327482272215952522849912116727202831993589692679521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G010082E0AtanP5 : Rat := ((400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G010082E0AtanP6 : Rat := ((83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G010082E0AtanH6_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 6 0 = q11EdgeS004G010082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082E0AtanH5_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 5 1 = q11EdgeS004G010082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-209198396135102060281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH6)) = q11EdgeS004G010082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E0AtanDown ^ 2) 5 0 q11EdgeS004G010082E0AtanH6 q11EdgeS004G010082E0AtanH5 q11EdgeS004G010082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdf2b589ff2fc518 : q11EdgeS004G010082E0AtanH4 = N3.frac (829253715419841639067967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanH4_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 4 2 = q11EdgeS004G010082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH4 = N3.frac (829253715419841639067967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fdf2b589ff2fc518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-209198396135102060281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-209198396135102060281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH5) = N3.frac (-209198396135102060281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-209198396135102060281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829253715419841639067967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH5)) = N3.frac (829253715419841639067967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829253715419841639067967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829253715419841639067967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH5)) = q11EdgeS004G010082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E0AtanDown ^ 2) 4 1 q11EdgeS004G010082E0AtanH5 q11EdgeS004G010082E0AtanH4 q11EdgeS004G010082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b399441240f81aa : q11EdgeS004G010082E0AtanH3 = N3.frac (563975736480775776338669773831919709751536832015) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanH3_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 3 3 = q11EdgeS004G010082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH3 = N3.frac (563975736480775776338669773831919709751536832015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5b399441240f81aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E0AtanH4 = N3.frac (829253715419841639067967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fdf2b589ff2fc518
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-209198396135102060281 : Int) * (829253715419841639067967 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-173478547254905222915924295725766322290118727 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH4) = N3.frac (-173478547254905222915924295725766322290118727) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-173478547254905222915924295725766322290118727 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563975736480775776338669773831919709751536832015 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH4)) = N3.frac (563975736480775776338669773831919709751536832015) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563975736480775776338669773831919709751536832015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563975736480775776338669773831919709751536832015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH4)) = q11EdgeS004G010082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E0AtanDown ^ 2) 3 2 q11EdgeS004G010082E0AtanH4 q11EdgeS004G010082E0AtanH3 q11EdgeS004G010082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a17d533d8174088 : q11EdgeS004G010082E0AtanH2 = N3.frac (42620282078244548248186300748416329334086665539031935666817202705689419) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanH2_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 2 4 = q11EdgeS004G010082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH2 = N3.frac (42620282078244548248186300748416329334086665539031935666817202705689419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4a17d533d8174088
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E0AtanH3 = N3.frac (563975736480775776338669773831919709751536832015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5b399441240f81aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-209198396135102060281 : Int) * (563975736480775776338669773831919709751536832015 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-16854688504413037313250229884553130590914245254466228650183185813745 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH3) = N3.frac (-16854688504413037313250229884553130590914245254466228650183185813745) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-16854688504413037313250229884553130590914245254466228650183185813745 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42620282078244548248186300748416329334086665539031935666817202705689419 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH3)) = N3.frac (42620282078244548248186300748416329334086665539031935666817202705689419) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42620282078244548248186300748416329334086665539031935666817202705689419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42620282078244548248186300748416329334086665539031935666817202705689419 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH3)) = q11EdgeS004G010082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E0AtanDown ^ 2) 2 3 q11EdgeS004G010082E0AtanH3 q11EdgeS004G010082E0AtanH2 q11EdgeS004G010082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a37212cd38b8db8c : q11EdgeS004G010082E0AtanH1 = N3.frac (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanH1_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 1 5 = q11EdgeS004G010082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH1 = N3.frac (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a37212cd38b8db8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E0AtanH2 = N3.frac (42620282078244548248186300748416329334086665539031935666817202705689419) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4a17d533d8174088
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-209198396135102060281 : Int) * (42620282078244548248186300748416329334086665539031935666817202705689419 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-8916094653594393907793402941828374189529616896732481610005927162079538180323772187401866739 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH2) = N3.frac (-8916094653594393907793402941828374189529616896732481610005927162079538180323772187401866739) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-8916094653594393907793402941828374189529616896732481610005927162079538180323772187401866739 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH2)) = N3.frac (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH2)) = q11EdgeS004G010082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E0AtanDown ^ 2) 1 4 q11EdgeS004G010082E0AtanH2 q11EdgeS004G010082E0AtanH1 q11EdgeS004G010082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a8d1439ae3a2543 : q11EdgeS004G010082E0AtanH0 = N3.frac (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanH0_exact : hsum (-q11EdgeS004G010082E0AtanDown ^ 2) 0 6 = q11EdgeS004G010082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge8 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (-209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082E0AtanH0 = N3.frac (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a8d1439ae3a2543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082E0AtanH1 = N3.frac (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a37212cd38b8db8c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-209198396135102060281 : Int) * (5368858882869448873840903214458929970986346942381339220069404859133487093194885132136767205901 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-1123156667371984478245133911662953427889987345984635610807994230204657710065519171737810588102703108184100840918181 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH1) = N3.frac (-1123156667371984478245133911662953427889987345984635610807994230204657710065519171737810588102703108184100840918181) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-1123156667371984478245133911662953427889987345984635610807994230204657710065519171737810588102703108184100840918181 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH1)) = N3.frac (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082E0AtanDown ^ 2)) * q11EdgeS004G010082E0AtanH1)) = q11EdgeS004G010082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082E0AtanDown ^ 2) 0 5 q11EdgeS004G010082E0AtanH1 q11EdgeS004G010082E0AtanH0 q11EdgeS004G010082E0AtanH1_exact hBridge33
theorem q11EdgeS004G010082E0AtanP0_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98e2262c988299c6 : q11EdgeS004G010082E0AtanP1 = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanP1_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP1 = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98e2262c988299c6
  have hBridge2 : q11EdgeS004G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge10 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (209198396135102060281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0AtanP0 * (q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209198396135102060281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (209198396135102060281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E0AtanP0 * (q11EdgeS004G010082E0AtanDown ^ 2)) = q11EdgeS004G010082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0AtanDown ^ 2) 0 q11EdgeS004G010082E0AtanP0 q11EdgeS004G010082E0AtanP1 q11EdgeS004G010082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bac190a231f2cded : q11EdgeS004G010082E0AtanP2 = N3.frac (43763968945499084632413585244170957798961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanP2_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP2 = N3.frac (43763968945499084632413585244170957798961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bac190a231f2cded
  have hBridge2 : q11EdgeS004G010082E0AtanP1 = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_98e2262c988299c6
  have hBridge3 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge10 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209198396135102060281 : Int) * (209198396135102060281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (43763968945499084632413585244170957798961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0AtanP1 * (q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (43763968945499084632413585244170957798961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43763968945499084632413585244170957798961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (43763968945499084632413585244170957798961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E0AtanP1 * (q11EdgeS004G010082E0AtanDown ^ 2)) = q11EdgeS004G010082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0AtanDown ^ 2) 1 q11EdgeS004G010082E0AtanP1 q11EdgeS004G010082E0AtanP2 q11EdgeS004G010082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1c31c210ae8f2f1 : q11EdgeS004G010082E0AtanP3 = N3.frac (9155352111904822295179800977328493641507648510980736101168041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanP3_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP3 = N3.frac (9155352111904822295179800977328493641507648510980736101168041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c1c31c210ae8f2f1
  have hBridge2 : q11EdgeS004G010082E0AtanP2 = N3.frac (43763968945499084632413585244170957798961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bac190a231f2cded
  have hBridge3 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge10 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43763968945499084632413585244170957798961 : Int) * (209198396135102060281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (9155352111904822295179800977328493641507648510980736101168041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0AtanP2 * (q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (9155352111904822295179800977328493641507648510980736101168041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9155352111904822295179800977328493641507648510980736101168041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (9155352111904822295179800977328493641507648510980736101168041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E0AtanP2 * (q11EdgeS004G010082E0AtanDown ^ 2)) = q11EdgeS004G010082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0AtanDown ^ 2) 2 q11EdgeS004G010082E0AtanP2 q11EdgeS004G010082E0AtanP3 q11EdgeS004G010082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5cf87b0d12878df : q11EdgeS004G010082E0AtanP4 = N3.frac (1915284977862608261732998855514327482272215952522849912116727202831993589692679521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanP4_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP4 = N3.frac (1915284977862608261732998855514327482272215952522849912116727202831993589692679521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c5cf87b0d12878df
  have hBridge2 : q11EdgeS004G010082E0AtanP3 = N3.frac (9155352111904822295179800977328493641507648510980736101168041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c1c31c210ae8f2f1
  have hBridge3 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge10 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9155352111904822295179800977328493641507648510980736101168041 : Int) * (209198396135102060281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1915284977862608261732998855514327482272215952522849912116727202831993589692679521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0AtanP3 * (q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (1915284977862608261732998855514327482272215952522849912116727202831993589692679521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1915284977862608261732998855514327482272215952522849912116727202831993589692679521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1915284977862608261732998855514327482272215952522849912116727202831993589692679521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E0AtanP3 * (q11EdgeS004G010082E0AtanDown ^ 2)) = q11EdgeS004G010082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0AtanDown ^ 2) 3 q11EdgeS004G010082E0AtanP3 q11EdgeS004G010082E0AtanP4 q11EdgeS004G010082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb97b8e3799081f5 : q11EdgeS004G010082E0AtanP5 = N3.frac (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanP5_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP5 = N3.frac (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cb97b8e3799081f5
  have hBridge2 : q11EdgeS004G010082E0AtanP4 = N3.frac (1915284977862608261732998855514327482272215952522849912116727202831993589692679521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c5cf87b0d12878df
  have hBridge3 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge10 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1915284977862608261732998855514327482272215952522849912116727202831993589692679521 : Int) * (209198396135102060281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0AtanP4 * (q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E0AtanP4 * (q11EdgeS004G010082E0AtanDown ^ 2)) = q11EdgeS004G010082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0AtanDown ^ 2) 4 q11EdgeS004G010082E0AtanP4 q11EdgeS004G010082E0AtanP5 q11EdgeS004G010082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3922178609a3d8d : q11EdgeS004G010082E0AtanP6 = N3.frac (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanP6_exact : (q11EdgeS004G010082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G010082E0AtanP6 = N3.frac (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d3922178609a3d8d
  have hBridge2 : q11EdgeS004G010082E0AtanP5 = N3.frac (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cb97b8e3799081f5
  have hBridge3 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14463692341 : Int) * (14463692341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (209198396135102060281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082E0AtanDown ^ 2) = (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanDown) := pow_two q11EdgeS004G010082E0AtanDown
  have hBridge10 : (q11EdgeS004G010082E0AtanDown ^ 2) = N3.frac (209198396135102060281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400674545510512103265379392755973301214666693402508233432752198458729347311431200605314284910556205401 : Int) * (209198396135102060281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082E0AtanP5 * (q11EdgeS004G010082E0AtanDown ^ 2)) = N3.frac (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082E0AtanP5 * (q11EdgeS004G010082E0AtanDown ^ 2)) = q11EdgeS004G010082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082E0AtanDown ^ 2) 5 q11EdgeS004G010082E0AtanP5 q11EdgeS004G010082E0AtanP6 q11EdgeS004G010082E0AtanP5_exact hBridge19
def q11EdgeS004G010082E0AtanSeries : QI := ⟨((17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437 : Rat) / (6435 * 2 ^ 494)), ((17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS004G010082E0AtanShifted : QI := ⟨((9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813 : Rat) / (613689422607421875 * 2 ^ 494)), ((9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G010082E0AtanPositive : QI := ⟨((39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349 : Rat) / (613689422607421875 * 2 ^ 494)), ((39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G010082E0AtanValue : QI := ⟨((1399950474131 : Rat) / 1099511627776), ((1399950474133 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1368c03d69a1490b : q11EdgeS004G010082E0AtanSeries.lo = N3.frac (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_095cd647a9893ab5 : q11EdgeS004G010082E0AtanSeries.hi = N3.frac (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanSeries_exact : atser q11EdgeS004G010082E0AtanRatio = q11EdgeS004G010082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082E0AtanRatio q11EdgeS004G010082E0AtanDown q11EdgeS004G010082E0AtanUp q11EdgeS004G010082E0AtanH0 q11EdgeS004G010082E0AtanP6 q11EdgeS004G010082E0AtanSeries
    q11EdgeS004G010082E0AtanDown_exact q11EdgeS004G010082E0AtanUp_exact q11EdgeS004G010082E0AtanH0_exact q11EdgeS004G010082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E0AtanDown = N3.frac (14463692341) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G010082E0AtanUp = N3.frac (57854769365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082E0AtanH0 = N3.frac (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a8d1439ae3a2543
  have hBridge7 : q11EdgeS004G010082E0AtanP6 = N3.frac (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d3922178609a3d8d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14463692341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14463692341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (14463692341 : Int) * (1217876410033582216151637669186530098666764446334040120678842332963647359595629434118891051672399374529270952609198939 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (17614989704087298652546248250420307088452455233692761621049287572032878146408178303339568587487518074472206757567444660159626199 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanH0) = N3.frac (17614989704087298652546248250420307088452455233692761621049287572032878146408178303339568587487518074472206757567444660159626199) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14463692341 : Int) * (83820472292960089742327215390543017693385803597958974944313946132870358731584847202118740823738735846672109951324519777681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) = N3.frac (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) / (13 : Rat)) = N3.frac (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((17614989704087298652546248250420307088452455233692761621049287572032878146408178303339568587487518074472206757567444660159626199 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanH0) - ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) / (13 : Rat))) = N3.frac (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((17614989704087298652546248250420307088452455233692761621049287572032878146408178303339568587487518074472206757567444660159626199 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1212353523122689558224770808760054368842851733857929469134284524181483575931946229268940110624873984650533547041282339513947702441221 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (17302362890732556401302771055196874069611811664824794119958757632328035261437650187415797085440301042984104955817051004784133908786915560794686434477227 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanH0) + ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) / (13 : Rat))) = N3.frac (17302362890732556401302771055196874069611811664824794119958757632328035261437650187415797085440301042984104955817051004784133908786915560794686434477227) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57854769365 : Int) * 274877906944 - (14463692341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G010082E0AtanUp - q11EdgeS004G010082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((17302362890732556401302771055196874069611811664824794119958757632328035261437650187415797085440301042984104955817051004784133908786915560794686434477227 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanH0) + ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G010082E0AtanUp - q11EdgeS004G010082E0AtanDown)) = N3.frac (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082E0AtanSeries.lo = N3.frac (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1368c03d69a1490b
  have hBridge52 : q11EdgeS004G010082E0AtanSeries.hi = N3.frac (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_095cd647a9893ab5
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanH0) - ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) / (13 : Rat))) = q11EdgeS004G010082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanH0) + ((q11EdgeS004G010082E0AtanDown * q11EdgeS004G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G010082E0AtanUp - q11EdgeS004G010082E0AtanDown)) = q11EdgeS004G010082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0983615d0f550bf4 : q11EdgeS004G010082E0AtanShifted.lo = N3.frac (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df73d8df9d14d16f : q11EdgeS004G010082E0AtanShifted.hi = N3.frac (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanShifted_exact : atanS q11EdgeS004G010082E0AtanReduced = q11EdgeS004G010082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082E0AtanReduced q11EdgeS004G010082E0AtanRatio q11EdgeS004G010082E0AtanIndex q11EdgeS004G010082E0AtanSeries q11EdgeS004G010082E0AtanShifted
    q11EdgeS004G010082E0AtanIndex_exact q11EdgeS004G010082E0AtanRatio_exact q11EdgeS004G010082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082E0AtanSeries.lo = N3.frac (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1368c03d69a1490b
  have hBridge9 : q11EdgeS004G010082E0AtanSeries.hi = N3.frac (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_095cd647a9893ab5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (17302362890732555201072783163734211427088710992370968965535541112977860818495971247747056912813534066733395437191806200755922337917399441986461017668437 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082E0AtanSeries.lo) = N3.frac (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (17302362891031897661516673797000707586652407452252997777944222702274364185068204671832418886182959565310061342657595441682458571507062451129415094404267 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082E0AtanSeries.hi) = N3.frac (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082E0AtanShifted.lo = N3.frac (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0983615d0f550bf4
  have hBridge21 : q11EdgeS004G010082E0AtanShifted.hi = N3.frac (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df73d8df9d14d16f
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082E0AtanSeries.lo) = q11EdgeS004G010082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082E0AtanSeries.hi) = q11EdgeS004G010082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c6992963b729fbc9 : q11EdgeS004G010082E0AtanPositive.lo = N3.frac (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80784329b64d5383 : q11EdgeS004G010082E0AtanPositive.hi = N3.frac (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082E0AtanPositive_exact : atanP q11EdgeS004G010082E0AtanMagnitude = q11EdgeS004G010082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082E0AtanMagnitude q11EdgeS004G010082E0AtanReduced q11EdgeS004G010082E0AtanShifted q11EdgeS004G010082E0AtanPositive
    q11EdgeS004G010082E0AtanReduced_exact q11EdgeS004G010082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E0AtanMagnitude = N3.frac (186797065192630280729) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (186797065192630280729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129515275698880280728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082E0AtanShifted.lo = N3.frac (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0983615d0f550bf4
  have hBridge24 : q11EdgeS004G010082E0AtanShifted.hi = N3.frac (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df73d8df9d14d16f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (9339522685175982948803821443668093316238537239753307286394594525628227861918060122418170493725393787422123442012194279789215614929120702538688070724383706439862736571 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082E0AtanShifted.hi) = N3.frac (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (9339522685147435427107525798352626345915293018497198637195609716635558191185334116135512500505047525220077667495664096948048417441676822250329014306980090415910463813 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082E0AtanShifted.lo) = N3.frac (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082E0AtanPositive.lo = N3.frac (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6992963b729fbc9
  have hBridge46 : q11EdgeS004G010082E0AtanPositive.hi = N3.frac (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80784329b64d5383
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082E0AtanShifted.hi) = q11EdgeS004G010082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082E0AtanShifted.lo) = q11EdgeS004G010082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082E0AtanValue_exact : atanI q11EdgeS004G010082E0AtanArgument = q11EdgeS004G010082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082E0AtanArgument q11EdgeS004G010082E0AtanMagnitude q11EdgeS004G010082E0AtanPositive q11EdgeS004G010082E0AtanValue
    q11EdgeS004G010082E0AtanMagnitude_exact q11EdgeS004G010082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E0AtanArgument = N3.frac (186797065192630280729) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (186797065192630280729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186797065192630280729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082E0AtanPositive.lo = N3.frac (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6992963b729fbc9
  have hBridge10 : q11EdgeS004G010082E0AtanPositive.hi = N3.frac (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80784329b64d5383
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1399950474131 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19577086008533110642915621127309366670375757057963800469488224643132315535426341764027290168104749877800972701524837948207723996596030159349487717731092214739657293824 rfl
  have hInt13 : (39964956203805054808365034878810725698381887809849521756720830428140317429728619799687001245690829447977848302827127210929058023599745927843304328922628527599709825349 : Int) * 1099511627776 < ((1399950474131 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11811120118472217496054032269126610169455850829612901648915955099350914369738020369526100102541454550970099644984930205436350571366813771816101786268907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS004G010082E0AtanPositive.lo) = N3.frac (1399950474131) 1099511627776 := root129_rdn_cert (1399950474131 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1399950474133 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19577212103350972252456629972064430159942909095334882324334820191156839212613975583120940485027319402370708224512429582619203040424345085424519319025933702531280535551 rfl
  have hInt17 : (39964956203833602330218271554761219309399980298087810290118973276570870611053366704682075388436997520847661028696888415914080582819738648899883758179846363279490045627 : Int) * 1099511627776 ≤ (1399950474133 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11810994023654355886513023424371546679888698792241819794069359551326390692550386550432449785618885026400364121997338571024871527538498845741070184974066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS004G010082E0AtanPositive.hi) = N3.frac (1399950474133) 1099511627776 := root129_rup_cert (1399950474133 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082E0AtanValue.lo = N3.frac (1399950474131) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G010082E0AtanValue.hi = N3.frac (1399950474133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1399950474131 : Int) * 1099511627776 = (1399950474131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082E0AtanPositive.lo) = q11EdgeS004G010082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1399950474133 : Int) * 1099511627776 = (1399950474133 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082E0AtanPositive.hi) = q11EdgeS004G010082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082E0 : EV := ⟨⟨((499553793695 : Rat) / 1099511627776), ((499553793709 : Rat) / 1099511627776)⟩, ⟨((900562257921 : Rat) / 1099511627776), ((450281128963 : Rat) / 549755813888)⟩, ⟨((1399950474131 : Rat) / 1099511627776), ((1399950474133 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G010082E0AtU_exact : edge q11EdgeS004G010082E0U q11EdgeS004G010082Y = q11EdgeS004G010082E0 := by
  refine q11Edge082_exact q11EdgeS004G010082E0U q11EdgeS004G010082Y q11EdgeS004G010082E0LogArgument q11EdgeS004G010082E0AtanArgument q11EdgeS004G010082E0LogValue q11EdgeS004G010082E0AtanValue q11EdgeS004G010082E0
    q11EdgeS004G010082E0LogArgument_exact q11EdgeS004G010082E0AtanArgument_exact q11EdgeS004G010082E0LogValue_exact q11EdgeS004G010082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082E0U = N3.frac (186797065192630280729) (86133886866642605000) := rfl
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
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (186797065192630280729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186797065192630280729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082E0LogValue.lo = N3.frac (900562257921) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G010082E0LogValue.hi = N3.frac (450281128963) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (900562257921 : Int) * (1099511627776 : Int) = (900562257921 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) = N3.frac (900562257921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (450281128963 : Int) * (549755813888 : Int) = (450281128963 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) = N3.frac (450281128963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082E0AtanValue.lo = N3.frac (1399950474131) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G010082E0AtanValue.hi = N3.frac (1399950474133) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((900562257921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198949369855 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) - (1 : Rat)) = N3.frac (-198949369855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18941042031083207771916599296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (186797065192630280729 : Int) * (-198949369855 : Int) * (18941042031083207771916599296000 : Int) = (-7432631682167429708205260004859 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) - (1 : Rat))) = N3.frac (-7432631682167429708205260004859) (18941042031083207771916599296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1399950474131 : Int) * (1183815126942700485744787456 : Int) = (1002395854510593087014765625 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.lo) = N3.frac (1002395854510593087014765625) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18941042031083207771916599296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18941042031083207771916599296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7432631682167429708205260004859 : Int) * 1183815126942700485744787456 + (1002395854510593087014765625 : Int) * 18941042031083207771916599296000) * (18941042031083207771916599296000 : Int) = (8605701990002059684030989995141 : Int) * 18941042031083207771916599296000 * 1183815126942700485744787456 := rfl
  have hBridge57 : ((q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.lo)) = N3.frac (8605701990002059684030989995141) (18941042031083207771916599296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((450281128963 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99474684925 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) - (1 : Rat)) = N3.frac (-99474684925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1894104203108320777191659929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (186797065192630280729 : Int) * (-99474684925 : Int) * (1894104203108320777191659929600 : Int) = (-743263168198063264301262972413 : Int) * 86133886866642605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) - (1 : Rat))) = N3.frac (-743263168198063264301262972413) (1894104203108320777191659929600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (1399950474133 : Int) * (1183815126942700485744787456 : Int) = (1002395854512025131752109375 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.hi) = N3.frac (1002395854512025131752109375) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1894104203108320777191659929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1894104203108320777191659929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-743263168198063264301262972413 : Int) * 1183815126942700485744787456 + (1002395854512025131752109375 : Int) * 1894104203108320777191659929600) * (1894104203108320777191659929600 : Int) = (860570199021176946502112027587 : Int) * 1894104203108320777191659929600 * 1183815126942700485744787456 := rfl
  have hBridge77 : ((q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.hi)) = N3.frac (860570199021176946502112027587) (1894104203108320777191659929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18941042031083207771916599296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (499553793695 : Int) * 18941042031083207771916599296000 ≤ (8605701990002059684030989995141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18262568110772583326285001916416 rfl
  have hInt80 : (8605701990002059684030989995141 : Int) * 1099511627776 < ((499553793695 : Int)+1) * 18941042031083207771916599296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678473920310624445631597379583 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.lo))) = N3.frac (499553793695) 1099511627776 := root129_rdn_cert (499553793695 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1894104203108320777191659929600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((499553793709 : Int)-1) * 1894104203108320777191659929600 < (860570199021176946502112027587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260736436369748824601984499711 rfl
  have hInt84 : (860570199021176946502112027587 : Int) * 1099511627776 ≤ (499553793709 : Int) * 1894104203108320777191659929600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633367766738571952589675429888 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.hi))) = N3.frac (499553793709) 1099511627776 := root129_rup_cert (499553793709 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082E0.g.lo = N3.frac (499553793695) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (499553793695 : Int) * 1099511627776 = (499553793695 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.lo))) = q11EdgeS004G010082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082E0.g.hi = N3.frac (499553793709) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (499553793709 : Int) * 1099511627776 = (499553793709 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082E0AtanValue.hi))) = q11EdgeS004G010082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082E0.l.lo = N3.frac (900562257921) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900562257921 : Int) * 1099511627776 = (900562257921 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.lo) = q11EdgeS004G010082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082E0.l.hi = N3.frac (450281128963) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (450281128963 : Int) * 549755813888 = (450281128963 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082E0LogValue.hi) = q11EdgeS004G010082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082E0.a.lo = N3.frac (1399950474131) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1399950474131 : Int) * 1099511627776 = (1399950474131 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G010082E0AtanValue.lo = q11EdgeS004G010082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082E0.a.hi = N3.frac (1399950474133) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1399950474133 : Int) * 1099511627776 = (1399950474133 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G010082E0AtanValue.hi = q11EdgeS004G010082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082E0_exact : edge (q11EdgeS004G010082X) q11EdgeS004G010082Y = q11EdgeS004G010082E0 := by
  rw [q11EdgeS004G010082E0U_exact]
  exact q11EdgeS004G010082E0AtU_exact

end Li2Lean.P0.Q11Data
end
