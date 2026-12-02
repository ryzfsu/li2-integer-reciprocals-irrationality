/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082F01U : Rat := ((870419578617057557789 : Rat) / 266039101064644805000)
def q11EdgeS004G034082F01LogArgument : Rat := ((826893372818516806865684015708525074568521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082F01AtanArgument : Rat := ((45811556769318818831 : Rat) / 13851520710000000000)
theorem q11EdgeS004G034082F01U_exact : q11EdgeS004G034082X + frequencyEdge 1 = q11EdgeS004G034082F01U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 2 + (3 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (870419578617057557789 : Int) * 266039101064644805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G034082X + frequencyEdge 1) = N3.frac (870419578617057557789) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082F01U = N3.frac (870419578617057557789) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (870419578617057557789 : Int) * 266039101064644805000 = (870419578617057557789 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X + frequencyEdge 1) = q11EdgeS004G034082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082F01LogArgument_exact : q11EdgeS004G034082F01U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082F01LogArgument := by
  have hBridge1 : q11EdgeS004G034082F01U = N3.frac (870419578617057557789) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (870419578617057557789 : Int) * (870419578617057557789 : Int) * (70776803295284292617219560813488025000000 : Int) = (757630242839896042485584015708525074568521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082F01U * q11EdgeS004G034082F01U) = N3.frac (757630242839896042485584015708525074568521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01U ^ 2) = (q11EdgeS004G034082F01U * q11EdgeS004G034082F01U) := pow_two q11EdgeS004G034082F01U
  have hBridge8 : (q11EdgeS004G034082F01U ^ 2) = N3.frac (757630242839896042485584015708525074568521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((757630242839896042485584015708525074568521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (826893372818516806865684015708525074568521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082F01U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (826893372818516806865684015708525074568521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082F01LogArgument = N3.frac (826893372818516806865684015708525074568521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826893372818516806865684015708525074568521 : Int) * 70776803295284292617219560813488025000000 = (826893372818516806865684015708525074568521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082F01U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082F01AtanArgument_exact : q11EdgeS004G034082F01U / q11EdgeS004G034082Y = q11EdgeS004G034082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G034082F01U = N3.frac (870419578617057557789) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13851520710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (870419578617057557789 : Int) * 53207820212928961 * (13851520710000000000 : Int) = (45811556769318818831 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082F01U / q11EdgeS004G034082Y) = N3.frac (45811556769318818831) (13851520710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082F01AtanArgument = N3.frac (45811556769318818831) (13851520710000000000) := rfl
  have hInt10 : (13851520710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13851520710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45811556769318818831 : Int) * 13851520710000000000 = (45811556769318818831 : Int) * 13851520710000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082F01U / q11EdgeS004G034082Y) = q11EdgeS004G034082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082F01LogK : Int := 4
def q11EdgeS004G034082F01LogDown : Rat := ((802857394667 : Rat) / 1099511627776)
def q11EdgeS004G034082F01LogUp : Rat := ((200714348667 : Rat) / 274877906944)
def q11EdgeS004G034082F01LogY : Rat := ((-296654233109 : Rat) / 1902369022443)
theorem q11EdgeS004G034082F01LogK_exact : logRed q11EdgeS004G034082F01LogArgument = q11EdgeS004G034082F01LogK := by
  have hBridge1 : q11EdgeS004G034082F01LogArgument = N3.frac (826893372818516806865684015708525074568521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (29354211346851383802383399516182681173881 : Int) * 826893372818516806865684015708525074568521 + (-342948560784219011695718716423261420036954 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082F01LogArgument.num = (826893372818516806865684015708525074568521 : Int) ∧ q11EdgeS004G034082F01LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (29354211346851383802383399516182681173881) (-342948560784219011695718716423261420036954) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 826893372818516806865684015708525074568521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (826893372818516806865684015708525074568521 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 826893372818516806865684015708525074568521 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1132428852724548681875512973015808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826893372818516806865684015708525074568521 : Int) * 1 * (1132428852724548681875512973015808400000000 : Int) = (826893372818516806865684015708525074568521 : Int) * 70776803295284292617219560813488025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082F01LogArgument / pow2z (4 : Int)) = N3.frac (826893372818516806865684015708525074568521) (1132428852724548681875512973015808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1132428852724548681875512973015808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132428852724548681875512973015808399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (826893372818516806865684015708525074568521 : Int) * 3 ≤ (4 : Int) * 1132428852724548681875512973015808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2049035292442644306904999844937658376294437 rfl
  have hBridge42 : (q11EdgeS004G034082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1132428852724548681875512973015808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132428852724548681875512973015808399999999 rfl
  have hInt45 : (2 : Int) * 1132428852724548681875512973015808400000000 ≤ (826893372818516806865684015708525074568521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215822413006453056846026101093958423705563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G034082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 826893372818516806865684015708525074568521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G034082F01LogDown_exact : rdn (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK) = q11EdgeS004G034082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogArgument = N3.frac (826893372818516806865684015708525074568521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1132428852724548681875512973015808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826893372818516806865684015708525074568521 : Int) * 1 * (1132428852724548681875512973015808400000000 : Int) = (826893372818516806865684015708525074568521 : Int) * 70776803295284292617219560813488025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK) = N3.frac (826893372818516806865684015708525074568521) (1132428852724548681875512973015808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1132428852724548681875512973015808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (802857394667 : Int) * 1132428852724548681875512973015808400000000 ≤ (826893372818516806865684015708525074568521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703248026918695967713352870092502758839296 rfl
  have hInt18 : (826893372818516806865684015708525074568521 : Int) * 1099511627776 < ((802857394667 : Int)+1) * 1132428852724548681875512973015808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429180825805852714162160102923305641160703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK)) = N3.frac (802857394667) 1099511627776 := root129_rdn_cert (802857394667 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F01LogDown = N3.frac (802857394667) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (802857394667 : Int) * 1099511627776 = (802857394667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK)) = q11EdgeS004G034082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F01LogUp_exact : rup (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK) = q11EdgeS004G034082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G034082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogArgument = N3.frac (826893372818516806865684015708525074568521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1132428852724548681875512973015808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826893372818516806865684015708525074568521 : Int) * 1 * (1132428852724548681875512973015808400000000 : Int) = (826893372818516806865684015708525074568521 : Int) * 70776803295284292617219560813488025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK) = N3.frac (826893372818516806865684015708525074568521) (1132428852724548681875512973015808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1132428852724548681875512973015808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((802857394668 : Int)-1) * 1132428852724548681875512973015808400000000 < (826893372818516806865684015708525074568521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703248026918695967713352870092502758839295 rfl
  have hInt18 : (826893372818516806865684015708525074568521 : Int) * 1099511627776 ≤ (802857394668 : Int) * 1132428852724548681875512973015808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429180825805852714162160102923305641160704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK)) = N3.frac (802857394668) 1099511627776 := root129_rup_cert (802857394668 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F01LogUp = N3.frac (200714348667) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (802857394668 : Int) * 274877906944 = (200714348667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082F01LogArgument / pow2z q11EdgeS004G034082F01LogK)) = q11EdgeS004G034082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F01LogY_exact : logCoordinate q11EdgeS004G034082F01LogDown = q11EdgeS004G034082F01LogY := by
  have hBridge1 : q11EdgeS004G034082F01LogDown = N3.frac (802857394667) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((802857394667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-296654233109 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082F01LogDown - (1 : Rat)) = N3.frac (-296654233109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((802857394667 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1902369022443 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082F01LogDown + (1 : Rat)) = N3.frac (1902369022443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-296654233109 : Int) * 1099511627776 * (1902369022443 : Int) = (-296654233109 : Int) * 1099511627776 * (1902369022443 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082F01LogDown - (1 : Rat)) / (q11EdgeS004G034082F01LogDown + (1 : Rat))) = N3.frac (-296654233109) (1902369022443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082F01LogDown = ((q11EdgeS004G034082F01LogDown - (1 : Rat)) / (q11EdgeS004G034082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082F01LogDown = N3.frac (-296654233109) (1902369022443) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt23 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-296654233109 : Int) * 1902369022443 = (-296654233109 : Int) * 1902369022443 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082F01LogDown = q11EdgeS004G034082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082F01LogH0 : Rat := ((240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588 : Rat) / 239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865)
def q11EdgeS004G034082F01LogH1 : Rat := ((22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683 : Rat) / 66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385)
def q11EdgeS004G034082F01LogH2 : Rat := ((3714334124159102909244715820547100089922911744225242357218310860436621687648 : Rat) / 18248590346970687113727011750931716967645828464397367409154788202001833365865)
def q11EdgeS004G034082F01LogH3 : Rat := ((146848438838259796440410348635315877372335175628295 : Rat) / 1008485798515163769231689614704838736171565076822077)
def q11EdgeS004G034082F01LogH4 : Rat := ((4511235608805721113424852 : Rat) / 39809086873058089814570739)
def q11EdgeS004G034082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F01LogP1 : Rat := ((88003734021488911805881 : Rat) / 3619007897550735437688249)
def q11EdgeS004G034082F01LogP2 : Rat := ((7744657201724964957490195649908931820626186161 : Rat) / 13097218162534594405606358632530373197033312686001)
def q11EdgeS004G034082F01LogP3 : Rat := ((681558752468212412852937394415484842767159154889889137221212200612841 : Rat) / 47398935966157628866823407145277186928950203803629525738064384940264502249)
def q11EdgeS004G034082F01LogP4 : Rat := ((59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921 : Rat) / 171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001)
def q11EdgeS004G034082F01LogP5 : Rat := ((5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401 : Rat) / 620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249)
def q11EdgeS004G034082F01LogP6 : Rat := ((464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281 : Rat) / 2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001)
theorem q11EdgeS004G034082F01LogH6_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 6 0 = q11EdgeS004G034082F01LogH6 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082F01LogH5_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 5 1 = q11EdgeS004G034082F01LogH5 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88003734021488911805881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3619007897550735437688249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH6)) = q11EdgeS004G034082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 5 0 q11EdgeS004G034082F01LogH6 q11EdgeS004G034082F01LogH5 q11EdgeS004G034082F01LogH6_exact hBridge32
theorem q11EdgeS004G034082F01LogH4_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 4 2 = q11EdgeS004G034082F01LogH4 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH4 = N3.frac (4511235608805721113424852) (39809086873058089814570739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39809086873058089814570739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88003734021488911805881 : Int) * (1 : Int) * (39809086873058089814570739 : Int) = (88003734021488911805881 : Int) * 3619007897550735437688249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH5) = N3.frac (88003734021488911805881) (39809086873058089814570739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39809086873058089814570739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39809086873058089814570739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39809086873058089814570739 + (88003734021488911805881 : Int) * 9) * (39809086873058089814570739 : Int) = (4511235608805721113424852 : Int) * 9 * 39809086873058089814570739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH5)) = N3.frac (4511235608805721113424852) (39809086873058089814570739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39809086873058089814570739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39809086873058089814570739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4511235608805721113424852 : Int) * 39809086873058089814570739 = (4511235608805721113424852 : Int) * 39809086873058089814570739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH5)) = q11EdgeS004G034082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 4 1 q11EdgeS004G034082F01LogH5 q11EdgeS004G034082F01LogH4 q11EdgeS004G034082F01LogH5_exact hBridge32
theorem q11EdgeS004G034082F01LogH3_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 3 3 = q11EdgeS004G034082F01LogH3 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH3 = N3.frac (146848438838259796440410348635315877372335175628295) (1008485798515163769231689614704838736171565076822077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F01LogH4 = N3.frac (4511235608805721113424852) (39809086873058089814570739) := rfl
  have hInt19 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39809086873058089814570739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144069399787880538461669944957834105167366439546011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88003734021488911805881 : Int) * (4511235608805721113424852 : Int) * (144069399787880538461669944957834105167366439546011 : Int) = (397005578625608282677200525354538886424105154612 : Int) * 3619007897550735437688249 * 39809086873058089814570739 := rfl
  have hBridge23 : ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH4) = N3.frac (397005578625608282677200525354538886424105154612) (144069399787880538461669944957834105167366439546011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144069399787880538461669944957834105167366439546011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1008485798515163769231689614704838736171565076822077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144069399787880538461669944957834105167366439546011 + (397005578625608282677200525354538886424105154612 : Int) * 7) * (1008485798515163769231689614704838736171565076822077 : Int) = (146848438838259796440410348635315877372335175628295 : Int) * 7 * 144069399787880538461669944957834105167366439546011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH4)) = N3.frac (146848438838259796440410348635315877372335175628295) (1008485798515163769231689614704838736171565076822077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1008485798515163769231689614704838736171565076822077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1008485798515163769231689614704838736171565076822077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146848438838259796440410348635315877372335175628295 : Int) * 1008485798515163769231689614704838736171565076822077 = (146848438838259796440410348635315877372335175628295 : Int) * 1008485798515163769231689614704838736171565076822077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH4)) = q11EdgeS004G034082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 3 2 q11EdgeS004G034082F01LogH4 q11EdgeS004G034082F01LogH3 q11EdgeS004G034082F01LogH4_exact hBridge32
theorem q11EdgeS004G034082F01LogH2_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 2 4 = q11EdgeS004G034082F01LogH2 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH2 = N3.frac (3714334124159102909244715820547100089922911744225242357218310860436621687648) (18248590346970687113727011750931716967645828464397367409154788202001833365865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F01LogH3 = N3.frac (146848438838259796440410348635315877372335175628295) (1008485798515163769231689614704838736171565076822077) := rfl
  have hInt19 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1008485798515163769231689614704838736171565076822077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3649718069394137422745402350186343393529165692879473481830957640400366673173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88003734021488911805881 : Int) * (146848438838259796440410348635315877372335175628295 : Int) * (3649718069394137422745402350186343393529165692879473481830957640400366673173 : Int) = (12923210952993097299862694072151339278749210269153775077470644007251002895 : Int) * 3619007897550735437688249 * 1008485798515163769231689614704838736171565076822077 := rfl
  have hBridge23 : ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH3) = N3.frac (12923210952993097299862694072151339278749210269153775077470644007251002895) (3649718069394137422745402350186343393529165692879473481830957640400366673173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3649718069394137422745402350186343393529165692879473481830957640400366673173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18248590346970687113727011750931716967645828464397367409154788202001833365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3649718069394137422745402350186343393529165692879473481830957640400366673173 + (12923210952993097299862694072151339278749210269153775077470644007251002895 : Int) * 5) * (18248590346970687113727011750931716967645828464397367409154788202001833365865 : Int) = (3714334124159102909244715820547100089922911744225242357218310860436621687648 : Int) * 5 * 3649718069394137422745402350186343393529165692879473481830957640400366673173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH3)) = N3.frac (3714334124159102909244715820547100089922911744225242357218310860436621687648) (18248590346970687113727011750931716967645828464397367409154788202001833365865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18248590346970687113727011750931716967645828464397367409154788202001833365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18248590346970687113727011750931716967645828464397367409154788202001833365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3714334124159102909244715820547100089922911744225242357218310860436621687648 : Int) * 18248590346970687113727011750931716967645828464397367409154788202001833365865 = (3714334124159102909244715820547100089922911744225242357218310860436621687648 : Int) * 18248590346970687113727011750931716967645828464397367409154788202001833365865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH3)) = q11EdgeS004G034082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 2 3 q11EdgeS004G034082F01LogH3 q11EdgeS004G034082F01LogH2 q11EdgeS004G034082F01LogH3_exact hBridge32
theorem q11EdgeS004G034082F01LogH1_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 1 5 = q11EdgeS004G034082F01LogH1 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH1 = N3.frac (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683) (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F01LogH2 = N3.frac (3714334124159102909244715820547100089922911744225242357218310860436621687648) (18248590346970687113727011750931716967645828464397367409154788202001833365865) := rfl
  have hInt19 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18248590346970687113727011750931716967645828464397367409154788202001833365865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88003734021488911805881 : Int) * (3714334124159102909244715820547100089922911744225242357218310860436621687648 : Int) * (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) = (326875272329437664515427322545081517878021440963037279389850245206852604586111236738062793591457888 : Int) * 3619007897550735437688249 * 18248590346970687113727011750931716967645828464397367409154788202001833365865 := rfl
  have hBridge23 : ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH2) = N3.frac (326875272329437664515427322545081517878021440963037279389850245206852604586111236738062793591457888) (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 + (326875272329437664515427322545081517878021440963037279389850245206852604586111236738062793591457888 : Int) * 3) * (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) = (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683 : Int) * 3 * 66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH2)) = N3.frac (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683) (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683 : Int) * 66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 = (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683 : Int) * 66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH2)) = q11EdgeS004G034082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 1 4 q11EdgeS004G034082F01LogH2 q11EdgeS004G034082F01LogH1 q11EdgeS004G034082F01LogH2_exact hBridge32
theorem q11EdgeS004G034082F01LogH0_exact : hsum (q11EdgeS004G034082F01LogY ^ 2) 0 6 = q11EdgeS004G034082F01LogH0 := by
  have hBridge1 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt2 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge6 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge8 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F01LogH0 = N3.frac (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588) (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F01LogH1 = N3.frac (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683) (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385) := rfl
  have hInt19 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88003734021488911805881 : Int) * (22340806133947781692524310549316622772667409148851437103247785403517022592119052248303196617000864683 : Int) * (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) = (1966074360837588562643668361585510485147975072580940740812187279159529176354540504630513765159875211365787383001304044600723 : Int) * 3619007897550735437688249 * 66041792584855032084026649680314623764368163123665199471573805474930509962598823034695401470228220385 := rfl
  have hBridge23 : ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH1) = N3.frac (1966074360837588562643668361585510485147975072580940740812187279159529176354540504630513765159875211365787383001304044600723) (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 + (1966074360837588562643668361585510485147975072580940740812187279159529176354540504630513765159875211365787383001304044600723 : Int) * 1) * (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) = (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588 : Int) * 1 * 239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH1)) = N3.frac (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588) (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588 : Int) * 239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 = (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588 : Int) * 239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F01LogY ^ 2) * q11EdgeS004G034082F01LogH1)) = q11EdgeS004G034082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 0 5 q11EdgeS004G034082F01LogH1 q11EdgeS004G034082F01LogH0 q11EdgeS004G034082F01LogH1_exact hBridge32
theorem q11EdgeS004G034082F01LogP0_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F01LogP0 := by
  have hBridge1 : q11EdgeS004G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082F01LogP1_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F01LogP1 := by
  have hBridge1 : q11EdgeS004G034082F01LogP1 = N3.frac (88003734021488911805881) (3619007897550735437688249) := rfl
  have hBridge2 : q11EdgeS004G034082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt4 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge8 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge10 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (88003734021488911805881 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1 * 3619007897550735437688249 := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogP0 * (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88003734021488911805881 : Int) * 3619007897550735437688249 = (88003734021488911805881 : Int) * 3619007897550735437688249 := rfl
  have hBridge19 : (q11EdgeS004G034082F01LogP0 * (q11EdgeS004G034082F01LogY ^ 2)) = q11EdgeS004G034082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 0 q11EdgeS004G034082F01LogP0 q11EdgeS004G034082F01LogP1 q11EdgeS004G034082F01LogP0_exact hBridge19
theorem q11EdgeS004G034082F01LogP2_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F01LogP2 := by
  have hBridge1 : q11EdgeS004G034082F01LogP2 = N3.frac (7744657201724964957490195649908931820626186161) (13097218162534594405606358632530373197033312686001) := rfl
  have hBridge2 : q11EdgeS004G034082F01LogP1 = N3.frac (88003734021488911805881) (3619007897550735437688249) := rfl
  have hBridge3 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt4 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge8 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge10 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge9.trans hBridge8
  have hInt11 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13097218162534594405606358632530373197033312686001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88003734021488911805881 : Int) * (88003734021488911805881 : Int) * (13097218162534594405606358632530373197033312686001 : Int) = (7744657201724964957490195649908931820626186161 : Int) * 3619007897550735437688249 * 3619007897550735437688249 := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogP1 * (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (7744657201724964957490195649908931820626186161) (13097218162534594405606358632530373197033312686001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13097218162534594405606358632530373197033312686001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13097218162534594405606358632530373197033312686001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7744657201724964957490195649908931820626186161 : Int) * 13097218162534594405606358632530373197033312686001 = (7744657201724964957490195649908931820626186161 : Int) * 13097218162534594405606358632530373197033312686001 := rfl
  have hBridge19 : (q11EdgeS004G034082F01LogP1 * (q11EdgeS004G034082F01LogY ^ 2)) = q11EdgeS004G034082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 1 q11EdgeS004G034082F01LogP1 q11EdgeS004G034082F01LogP2 q11EdgeS004G034082F01LogP1_exact hBridge19
theorem q11EdgeS004G034082F01LogP3_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F01LogP3 := by
  have hBridge1 : q11EdgeS004G034082F01LogP3 = N3.frac (681558752468212412852937394415484842767159154889889137221212200612841) (47398935966157628866823407145277186928950203803629525738064384940264502249) := rfl
  have hBridge2 : q11EdgeS004G034082F01LogP2 = N3.frac (7744657201724964957490195649908931820626186161) (13097218162534594405606358632530373197033312686001) := rfl
  have hBridge3 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt4 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge8 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge10 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge9.trans hBridge8
  have hInt11 : (13097218162534594405606358632530373197033312686001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47398935966157628866823407145277186928950203803629525738064384940264502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7744657201724964957490195649908931820626186161 : Int) * (88003734021488911805881 : Int) * (47398935966157628866823407145277186928950203803629525738064384940264502249 : Int) = (681558752468212412852937394415484842767159154889889137221212200612841 : Int) * 13097218162534594405606358632530373197033312686001 * 3619007897550735437688249 := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogP2 * (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (681558752468212412852937394415484842767159154889889137221212200612841) (47398935966157628866823407145277186928950203803629525738064384940264502249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47398935966157628866823407145277186928950203803629525738064384940264502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47398935966157628866823407145277186928950203803629525738064384940264502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681558752468212412852937394415484842767159154889889137221212200612841 : Int) * 47398935966157628866823407145277186928950203803629525738064384940264502249 = (681558752468212412852937394415484842767159154889889137221212200612841 : Int) * 47398935966157628866823407145277186928950203803629525738064384940264502249 := rfl
  have hBridge19 : (q11EdgeS004G034082F01LogP2 * (q11EdgeS004G034082F01LogY ^ 2)) = q11EdgeS004G034082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 2 q11EdgeS004G034082F01LogP2 q11EdgeS004G034082F01LogP3 q11EdgeS004G034082F01LogP2_exact hBridge19
theorem q11EdgeS004G034082F01LogP4_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F01LogP4 := by
  have hBridge1 : q11EdgeS004G034082F01LogP4 = N3.frac (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921) (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001) := rfl
  have hBridge2 : q11EdgeS004G034082F01LogP3 = N3.frac (681558752468212412852937394415484842767159154889889137221212200612841) (47398935966157628866823407145277186928950203803629525738064384940264502249) := rfl
  have hBridge3 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt4 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge8 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge10 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge9.trans hBridge8
  have hInt11 : (47398935966157628866823407145277186928950203803629525738064384940264502249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681558752468212412852937394415484842767159154889889137221212200612841 : Int) * (88003734021488911805881 : Int) * (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 : Int) = (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921 : Int) * 47398935966157628866823407145277186928950203803629525738064384940264502249 * 3619007897550735437688249 := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogP3 * (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921) (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921 : Int) * 171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 = (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921 : Int) * 171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 := rfl
  have hBridge19 : (q11EdgeS004G034082F01LogP3 * (q11EdgeS004G034082F01LogY ^ 2)) = q11EdgeS004G034082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 3 q11EdgeS004G034082F01LogP3 q11EdgeS004G034082F01LogP4 q11EdgeS004G034082F01LogP3_exact hBridge19
theorem q11EdgeS004G034082F01LogP5_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F01LogP5 := by
  have hBridge1 : q11EdgeS004G034082F01LogP5 = N3.frac (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401) (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249) := rfl
  have hBridge2 : q11EdgeS004G034082F01LogP4 = N3.frac (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921) (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001) := rfl
  have hBridge3 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt4 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge8 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge10 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge9.trans hBridge8
  have hInt11 : (171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59979715172230364558523779443520928823417189359612420297810087031719260432345195148227917921 : Int) * (88003734021488911805881 : Int) * (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 : Int) = (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401 : Int) * 171537123597026057361108180987830191595761462658870647978113780454364960941815124765442601221372001 * 3619007897550735437688249 := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogP4 * (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401) (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401 : Int) * 620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 = (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401 : Int) * 620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 := rfl
  have hBridge19 : (q11EdgeS004G034082F01LogP4 * (q11EdgeS004G034082F01LogY ^ 2)) = q11EdgeS004G034082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 4 q11EdgeS004G034082F01LogP4 q11EdgeS004G034082F01LogP5 q11EdgeS004G034082F01LogP4_exact hBridge19
theorem q11EdgeS004G034082F01LogP6_exact : (q11EdgeS004G034082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F01LogP6 := by
  have hBridge1 : q11EdgeS004G034082F01LogP6 = N3.frac (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281) (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001) := rfl
  have hBridge2 : q11EdgeS004G034082F01LogP5 = N3.frac (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401) (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249) := rfl
  have hBridge3 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hInt4 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge8 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge10 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge9.trans hBridge8
  have hInt11 : (620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5278438900701623998809274937030134052242091971278798118147805954244322694911191661628176996390196761168736753093401 : Int) * (88003734021488911805881 : Int) * (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 : Int) = (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281 : Int) * 620794205020773920148616899045949292093416861797702050155084393783075765683071070645891760834515988080452044558307495316249 * 3619007897550735437688249 := rfl
  have hBridge15 : (q11EdgeS004G034082F01LogP5 * (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281) (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281 : Int) * 2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 = (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281 : Int) * 2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 := rfl
  have hBridge19 : (q11EdgeS004G034082F01LogP5 * (q11EdgeS004G034082F01LogY ^ 2)) = q11EdgeS004G034082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01LogY ^ 2) 5 q11EdgeS004G034082F01LogP5 q11EdgeS004G034082F01LogP6 q11EdgeS004G034082F01LogP5_exact hBridge19
def q11EdgeS004G034082F01LogPositive : QI := ⟨((168922399947 : Rat) / 68719476736), ((675689599825 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082F01LogPositive_exact : logPos q11EdgeS004G034082F01LogArgument q11EdgeS004G034082F01LogK = q11EdgeS004G034082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082F01LogArgument q11EdgeS004G034082F01LogK q11EdgeS004G034082F01LogDown q11EdgeS004G034082F01LogUp q11EdgeS004G034082F01LogY q11EdgeS004G034082F01LogH0 q11EdgeS004G034082F01LogP6 q11EdgeS004G034082F01LogPositive
    q11EdgeS004G034082F01LogDown_exact q11EdgeS004G034082F01LogUp_exact q11EdgeS004G034082F01LogY_exact q11EdgeS004G034082F01LogH0_exact q11EdgeS004G034082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F01LogDown = N3.frac (802857394667) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082F01LogUp = N3.frac (200714348667) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G034082F01LogY = N3.frac (-296654233109) (1902369022443) := rfl
  have hBridge7 : q11EdgeS004G034082F01LogH0 = N3.frac (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588) (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865) := rfl
  have hBridge8 : q11EdgeS004G034082F01LogP6 = N3.frac (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281) (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (802857394667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802857394666 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1902369022443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1902369022442 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-296654233109 : Int) * 1 < (0 : Int) * 1902369022443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296654233108 rfl
  have hBridge16 : q11EdgeS004G034082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082F01LogY) = N3.frac (296654233109) (1902369022443) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-296654233109) (1902369022443))
  have hInt18 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-296654233109 : Int) * (240971843293835547819861174494275987941113466864696230050519678885643698964336902703298841686448530622339824537949689741356588 : Int) * (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) = (-71485317373194908985663813598443474112864347364298742791880355666733571226083421412155466844941389089570123151495085477446623174444872092 : Int) * 1902369022443 * 239005768932997959257217506132690477455965491792115289309707491606484169787982362198668327921288655410974037154948385696755865 := rfl
  have hBridge22 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0) = N3.frac (-71485317373194908985663813598443474112864347364298742791880355666733571226083421412155466844941389089570123151495085477446623174444872092) (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-71485317373194908985663813598443474112864347364298742791880355666733571226083421412155466844941389089570123151495085477446623174444872092 : Int) * (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) = (-142970634746389817971327627196886948225728694728597485583760711333467142452166842824310933689882778179140246302990170954893246348889744184 : Int) * 1 * 454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) = N3.frac (-142970634746389817971327627196886948225728694728597485583760711333467142452166842824310933689882778179140246302990170954893246348889744184) (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4273974734277887161694042528650264510290424447337445478908406768672241936866065970203271873936261839028495826246105923177458898154560556711481281298236288716443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296654233109 : Int) * (464522333066026039769136403693468731998643615939436114408714056734908338700225997471539863513637894009808203836426734916409812095974091281 : Int) * (4273974734277887161694042528650264510290424447337445478908406768672241936866065970203271873936261839028495826246105923177458898154560556711481281298236288716443 : Int) = (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * 1902369022443 * 2246659130723911234285936481077536516557656483171225470503668601705771860655544797834111035317179723494774826467880044701541633046933421559726058001 := rfl
  have hBridge32 : ((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) = N3.frac (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629) (4273974734277887161694042528650264510290424447337445478908406768672241936866065970203271873936261839028495826246105923177458898154560556711481281298236288716443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1902369022443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-296654233109 : Int) * (-296654233109 : Int) * (3619007897550735437688249 : Int) = (88003734021488911805881 : Int) * 1902369022443 * 1902369022443 := rfl
  have hBridge37 : (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) = N3.frac (88003734021488911805881) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082F01LogY ^ 2) = (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogY) := pow_two q11EdgeS004G034082F01LogY
  have hBridge39 : (q11EdgeS004G034082F01LogY ^ 2) = N3.frac (88003734021488911805881) (3619007897550735437688249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3619007897550735437688249 - (88003734021488911805881 : Int) * 1) * (3619007897550735437688249 : Int) = (3531004163529246525882368 : Int) * 1 * 3619007897550735437688249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2)) = N3.frac (3531004163529246525882368) (3619007897550735437688249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4273974734277887161694042528650264510290424447337445478908406768672241936866065970203271873936261839028495826246105923177458898154560556711481281298236288716443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3619007897550735437688249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4170044113959399181805866836971256149863212320062843158132694991046311278312667236197971307615175665894949864509013175296815663772933797055880336333902473854976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3531004163529246525882368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * 3619007897550735437688249 * (4170044113959399181805866836971256149863212320062843158132694991046311278312667236197971307615175665894949864509013175296815663772933797055880336333902473854976 : Int) = (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * 4273974734277887161694042528650264510290424447337445478908406768672241936866065970203271873936261839028495826246105923177458898154560556711481281298236288716443 * (3531004163529246525882368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))) = N3.frac (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629) (4170044113959399181805866836971256149863212320062843158132694991046311278312667236197971307615175665894949864509013175296815663772933797055880336333902473854976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4170044113959399181805866836971256149863212320062843158132694991046311278312667236197971307615175665894949864509013175296815663772933797055880336333902473854976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * (2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 : Int) = (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * 1 * 4170044113959399181805866836971256149863212320062843158132694991046311278312667236197971307615175665894949864509013175296815663772933797055880336333902473854976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2)))) = N3.frac (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629) (2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G034082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G034082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G034082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((200714348667 : Int) * 1099511627776 - (802857394667 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G034082F01LogUp - q11EdgeS004G034082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (802857394667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (802857394667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (802857394667 : Int) = (1 : Int) * 1099511627776 * (802857394667 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082F01LogUp - q11EdgeS004G034082F01LogDown) / q11EdgeS004G034082F01LogDown) = N3.frac (1) (802857394667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (802733491937184342497629366116966808848668371612097307940543785776414921075188442968109476715921315684777848917985036244637015276289755933256964744276226217082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-142970634746389817971327627196886948225728694728597485583760711333467142452166842824310933689882778179140246302990170954893246348889744184 : Int) * 2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 - (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * 454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195) * (802733491937184342497629366116966808848668371612097307940543785776414921075188442968109476715921315684777848917985036244637015276289755933256964744276226217082880 : Int) = (-252414953329014772954063512966490946699079482052213607603927863004049013736037843177505336263895299374938523851644540413651193027026693961831742944738867290786021 : Int) * 454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 * 2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) = N3.frac (-252414953329014772954063512966490946699079482052213607603927863004049013736037843177505336263895299374938523851644540413651193027026693961831742944738867290786021) (802733491937184342497629366116966808848668371612097307940543785776414921075188442968109476715921315684777848917985036244637015276289755933256964744276226217082880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (802733491937184342497629366116966808848668371612097307940543785776414921075188442968109476715921315684777848917985036244637015276289755933256964744276226217082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (76554631417959627389681755649277382740847432290277224344305399491921894176024288460551211997596866196134362117575172066177083518628097146344849085261938688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-252414953329014772954063512966490946699079482052213607603927863004049013736037843177505336263895299374938523851644540413651193027026693961831742944738867290786021 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 802733491937184342497629366116966808848668371612097307940543785776414921075188442968109476715921315684777848917985036244637015276289755933256964744276226217082880) * (76554631417959627389681755649277382740847432290277224344305399491921894176024288460551211997596866196134362117575172066177083518628097146344849085261938688000000000000000000000 : Int) = (188182341897981729288492444974953893673566518256893389074079488075834038080212094490044253032799993525804680657346691856782512200088396043129280365548993394859532400939926396459 : Int) * 802733491937184342497629366116966808848668371612097307940543785776414921075188442968109476715921315684777848917985036244637015276289755933256964744276226217082880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogK : Rat) * L2.lo)) = N3.frac (188182341897981729288492444974953893673566518256893389074079488075834038080212094490044253032799993525804680657346691856782512200088396043129280365548993394859532400939926396459) (76554631417959627389681755649277382740847432290277224344305399491921894176024288460551211997596866196134362117575172066177083518628097146344849085261938688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-142970634746389817971327627196886948225728694728597485583760711333467142452166842824310933689882778179140246302990170954893246348889744184 : Int) * 2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 + (137802516477705427489937495244900201803128270714712149109815853487562549726524769124904231263960779610201477633271924725492386026893985955298218422629 : Int) * 454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195) * (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 : Int) = (-84138317740968945088743444599746358453502108887934946384533169396496935516871559962693754679239680433896241183929800878677270329465852240374457919719746368453897 : Int) * 454677171003304866917466809533872741043400002199308103099262369077700917719718440945206623144007261643000561476912321418058378336476878195 * 2085022056979699590902933418485628074931606160031421579066347495523155639156333618098985653807587832947474932254506587648407831886466898527940168166951236927488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) = N3.frac (-84138317740968945088743444599746358453502108887934946384533169396496935516871559962693754679239680433896241183929800878677270329465852240374457919719746368453897) (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (802857394667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-84138317740968945088743444599746358453502108887934946384533169396496935516871559962693754679239680433896241183929800878677270329465852240374457919719746368453897 : Int) * 802857394667 + (1 : Int) * 267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960) * (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 : Int) = (-84138317740635663197808490972213020464704081039059037277146740574883857651585209946783290235815634392404425437857360961646362446022652056263701554798965481291017 : Int) * 267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 * 802857394667 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogUp - q11EdgeS004G034082F01LogDown) / q11EdgeS004G034082F01LogDown)) = N3.frac (-84138317740635663197808490972213020464704081039059037277146740574883857651585209946783290235815634392404425437857360961646362446022652056263701554798965481291017) (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25518210472653209129893918549759127580282477430092408114768466497307298058674762820183737332532288732044787372525057355392361172876032382114949695087312896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-84138317740635663197808490972213020464704081039059037277146740574883857651585209946783290235815634392404425437857360961646362446022652056263701554798965481291017 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960) * (25518210472653209129893918549759127580282477430092408114768466497307298058674762820183737332532288732044787372525057355392361172876032382114949695087312896000000000000000000000 : Int) = (62727447302732107832207727872154654274034328806460914180288379912436909775829606386826437375448926610397954740349953664004866670348789775569358483228878747645323700188221852487 : Int) * 267577830645728114165876455372322269616222790537365769313514595258804973691729480989369825571973771894925949639328345414879005092096585311085654914758742072360960 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogUp - q11EdgeS004G034082F01LogDown) / q11EdgeS004G034082F01LogDown)) + ((q11EdgeS004G034082F01LogK : Rat) * L2.hi)) = N3.frac (62727447302732107832207727872154654274034328806460914180288379912436909775829606386826437375448926610397954740349953664004866670348789775569358483228878747645323700188221852487) (25518210472653209129893918549759127580282477430092408114768466497307298058674762820183737332532288732044787372525057355392361172876032382114949695087312896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (76554631417959627389681755649277382740847432290277224344305399491921894176024288460551211997596866196134362117575172066177083518628097146344849085261938688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2702758399152 : Int) * 76554631417959627389681755649277382740847432290277224344305399491921894176024288460551211997596866196134362117575172066177083518628097146344849085261938688000000000000000000000 ≤ (188182341897981729288492444974953893673566518256893389074079488075834038080212094490044253032799993525804680657346691856782512200088396043129280365548993394859532400939926396459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73690153195028098107895841319150695310288510633606984896412479390212088561617036229663449283713682202977999017901399774292129967088773708661074485421588451671944560265012445184 rfl
  have hInt115 : (188182341897981729288492444974953893673566518256893389074079488075834038080212094490044253032799993525804680657346691856782512200088396043129280365548993394859532400939926396459 : Int) * 1099511627776 < ((2702758399152 : Int)+1) * 76554631417959627389681755649277382740847432290277224344305399491921894176024288460551211997596866196134362117575172066177083518628097146344849085261938688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2864478222931529281785914330126687430558921656670239447892920101709805614407252230887762713883183993156363099673772291884953551539323437683774599840350236328055439734987554815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogK : Rat) * L2.lo))) = N3.frac (2702758399152) 1099511627776 := root129_rdn_cert (2702758399152 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25518210472653209129893918549759127580282477430092408114768466497307298058674762820183737332532288732044787372525057355392361172876032382114949695087312896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2702758399300 : Int)-1) * 25518210472653209129893918549759127580282477430092408114768466497307298058674762820183737332532288732044787372525057355392361172876032382114949695087312896000000000000000000000 < (62727447302732107832207727872154654274034328806460914180288379912436909775829606386826437375448926610397954740349953664004866670348789775569358483228878747645323700188221852487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17074813202697683257545604359008623280794886166058538358224819751165638064625199524337784496353537560720951367742082206543542560799708970964941358722128804383206610995523878911 rfl
  have hInt119 : (62727447302732107832207727872154654274034328806460914180288379912436909775829606386826437375448926610397954740349953664004866670348789775569358483228878747645323700188221852487 : Int) * 1099511627776 ≤ (2702758399300 : Int) * 25518210472653209129893918549759127580282477430092408114768466497307298058674762820183737332532288732044787372525057355392361172876032382114949695087312896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8443397269955525872348314190750504299487591264033869756543646746141659994049563295845952836178751171323836004782975148848818612076323411150008336365184091616793389004476121088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogUp - q11EdgeS004G034082F01LogDown) / q11EdgeS004G034082F01LogDown)) + ((q11EdgeS004G034082F01LogK : Rat) * L2.hi))) = N3.frac (2702758399300) 1099511627776 := root129_rup_cert (2702758399300 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082F01LogPositive.lo = N3.frac (168922399947) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G034082F01LogPositive.hi = N3.frac (675689599825) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2702758399152 : Int) * 68719476736 = (168922399947 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogK : Rat) * L2.lo))) = q11EdgeS004G034082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2702758399300 : Int) * 274877906944 = (675689599825 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082F01LogY * q11EdgeS004G034082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F01LogY) * q11EdgeS004G034082F01LogP6) / ((1 : Rat) - (q11EdgeS004G034082F01LogY ^ 2))))) + ((q11EdgeS004G034082F01LogUp - q11EdgeS004G034082F01LogDown) / q11EdgeS004G034082F01LogDown)) + ((q11EdgeS004G034082F01LogK : Rat) * L2.hi))) = q11EdgeS004G034082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082F01LogValue : QI := ⟨((168922399947 : Rat) / 68719476736), ((675689599825 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082F01LogValue_exact : logI q11EdgeS004G034082F01LogArgument = q11EdgeS004G034082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082F01LogArgument q11EdgeS004G034082F01LogK q11EdgeS004G034082F01LogPositive q11EdgeS004G034082F01LogValue q11EdgeS004G034082F01LogK_exact q11EdgeS004G034082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F01LogArgument = N3.frac (826893372818516806865684015708525074568521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (826893372818516806865684015708525074568521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826893372818516806865684015708525074568520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F01LogPositive.lo = N3.frac (168922399947) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G034082F01LogPositive.hi = N3.frac (675689599825) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G034082F01LogValue.lo = N3.frac (168922399947) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G034082F01LogValue.hi = N3.frac (675689599825) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168922399947 : Int) * 68719476736 = (168922399947 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G034082F01LogPositive.lo = q11EdgeS004G034082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (675689599825 : Int) * 274877906944 = (675689599825 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G034082F01LogPositive.hi = q11EdgeS004G034082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082F01AtanMagnitude : Rat := ((45811556769318818831 : Rat) / 13851520710000000000)
def q11EdgeS004G034082F01AtanReduced : Rat := ((13851520710000000000 : Rat) / 45811556769318818831)
def q11EdgeS004G034082F01AtanRatio : Rat := ((9594526070681181169 : Rat) / 197097747787275275324)
def q11EdgeS004G034082F01AtanDown : Rat := ((53523153339 : Rat) / 1099511627776)
def q11EdgeS004G034082F01AtanUp : Rat := ((13380788335 : Rat) / 274877906944)
def q11EdgeS004G034082F01AtanIndex : Nat := 1
theorem q11EdgeS004G034082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082F01AtanArgument = q11EdgeS004G034082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082F01AtanArgument = N3.frac (45811556769318818831) (13851520710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13851520710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13851520709999999999 rfl
  have hInt5 : (0 : Int) * 13851520710000000000 ≤ (45811556769318818831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45811556769318818831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082F01AtanMagnitude = N3.frac (45811556769318818831) (13851520710000000000) := rfl
  have hInt8 : (13851520710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13851520710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45811556769318818831 : Int) * 13851520710000000000 = (45811556769318818831 : Int) * 13851520710000000000 := rfl
  have hBridge11 : q11EdgeS004G034082F01AtanArgument = q11EdgeS004G034082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082F01AtanMagnitude = q11EdgeS004G034082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G034082F01AtanMagnitude = N3.frac (45811556769318818831) (13851520710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13851520710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13851520709999999999 rfl
  have hInt5 : (1 : Int) * 13851520710000000000 < (45811556769318818831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31960036059318818830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13851520710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13851520710000000000 * (45811556769318818831 : Int) = (13851520710000000000 : Int) * 1 * (45811556769318818831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082F01AtanMagnitude) = N3.frac (13851520710000000000) (45811556769318818831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082F01AtanReduced = N3.frac (13851520710000000000) (45811556769318818831) := rfl
  have hInt14 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13851520710000000000 : Int) * 45811556769318818831 = (13851520710000000000 : Int) * 45811556769318818831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082F01AtanMagnitude) = q11EdgeS004G034082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082F01AtanIndex_exact : atIdx q11EdgeS004G034082F01AtanReduced = q11EdgeS004G034082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G034082F01AtanReduced = N3.frac (13851520710000000000) (45811556769318818831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (45811556769318818831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45811556769318818830 rfl
  have hInt12 : (1 : Int) * 45811556769318818831 ≤ (13851520710000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65000608910681181169 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (45811556769318818831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45811556769318818830 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (13851520710000000000 : Int) * 8 < (3 : Int) * 45811556769318818831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26622504627956456492 rfl
  have hBridge25 : q11EdgeS004G034082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G034082F01AtanIndex]
theorem q11EdgeS004G034082F01AtanRatio_exact : (q11EdgeS004G034082F01AtanReduced - (q11EdgeS004G034082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082F01AtanReduced * ((q11EdgeS004G034082F01AtanIndex : Rat) / 4)) = q11EdgeS004G034082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G034082F01AtanReduced = N3.frac (13851520710000000000) (45811556769318818831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G034082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G034082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183246227077275275324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13851520710000000000 : Int) * 4 - (1 : Int) * 45811556769318818831) * (183246227077275275324 : Int) = (9594526070681181169 : Int) * 45811556769318818831 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082F01AtanReduced - ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9594526070681181169) (183246227077275275324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13851520710000000000 : Int) * (1 : Int) * (45811556769318818831 : Int) = (3462880177500000000 : Int) * 45811556769318818831 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082F01AtanReduced * ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3462880177500000000) (45811556769318818831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 45811556769318818831 + (3462880177500000000 : Int) * 1) * (45811556769318818831 : Int) = (49274436946818818831 : Int) * 1 * 45811556769318818831 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082F01AtanReduced * ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (49274436946818818831) (45811556769318818831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (183246227077275275324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45811556769318818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197097747787275275324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49274436946818818831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9594526070681181169 : Int) * 45811556769318818831 * (197097747787275275324 : Int) = (9594526070681181169 : Int) * 183246227077275275324 * (49274436946818818831 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082F01AtanReduced - ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F01AtanReduced * ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9594526070681181169) (197097747787275275324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082F01AtanRatio = N3.frac (9594526070681181169) (197097747787275275324) := rfl
  have hInt35 : (197097747787275275324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (197097747787275275324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9594526070681181169 : Int) * 197097747787275275324 = (9594526070681181169 : Int) * 197097747787275275324 := rfl
  have hBridge38 : ((q11EdgeS004G034082F01AtanReduced - ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F01AtanReduced * ((q11EdgeS004G034082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082F01AtanDown_exact : rdn q11EdgeS004G034082F01AtanRatio = q11EdgeS004G034082F01AtanDown := by
  have hBridge1 : q11EdgeS004G034082F01AtanRatio = N3.frac (9594526070681181169) (197097747787275275324) := rfl
  have hInt2 : 0 < (197097747787275275324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53523153339 : Int) * 197097747787275275324 ≤ (9594526070681181169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124052222087653643308 rfl
  have hInt4 : (9594526070681181169 : Int) * 1099511627776 < ((53523153339 : Int)+1) * 197097747787275275324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73045525699621632015 rfl
  have hBridge5 : (rdn q11EdgeS004G034082F01AtanRatio) = N3.frac (53523153339) 1099511627776 := root129_rdn_cert (53523153339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53523153339 : Int) * 1099511627776 = (53523153339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082F01AtanRatio) = q11EdgeS004G034082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082F01AtanUp_exact : rup q11EdgeS004G034082F01AtanRatio = q11EdgeS004G034082F01AtanUp := by
  have hBridge1 : q11EdgeS004G034082F01AtanRatio = N3.frac (9594526070681181169) (197097747787275275324) := rfl
  have hInt2 : 0 < (197097747787275275324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53523153340 : Int)-1) * 197097747787275275324 < (9594526070681181169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124052222087653643307 rfl
  have hInt4 : (9594526070681181169 : Int) * 1099511627776 ≤ (53523153340 : Int) * 197097747787275275324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73045525699621632016 rfl
  have hBridge5 : (rup q11EdgeS004G034082F01AtanRatio) = N3.frac (53523153340) 1099511627776 := root129_rup_cert (53523153340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F01AtanUp = N3.frac (13380788335) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53523153340 : Int) * 274877906944 = (13380788335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082F01AtanRatio) = q11EdgeS004G034082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082F01AtanH0 : Rat := ((993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G034082F01AtanH1 : Rat := ((821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G034082F01AtanH2 : Rat := ((135817373322261582532833830567575639237518718603727821068553559367290187077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G034082F01AtanH3 : Rat := ((16046945484478776383980509737332530090202510246935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G034082F01AtanH4 : Rat := ((13272401464270769960127647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G034082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F01AtanP1 : Rat := ((2864727943350106848921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G034082F01AtanP2 : Rat := ((8206666189410932995401911004667391918864241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G034082F01AtanP3 : Rat := ((23509865954552040501349717258876711894688553924579162113696333961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G034082F01AtanP4 : Rat := ((67349369944420563559787576942691799913614388927483209433853429253381221641955388506081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G034082F01AtanP5 : Rat := ((192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G034082F01AtanP6 : Rat := ((552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G034082F01AtanH6_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 6 0 = q11EdgeS004G034082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082F01AtanH5_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 5 1 = q11EdgeS004G034082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2864727943350106848921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH6)) = q11EdgeS004G034082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F01AtanDown ^ 2) 5 0 q11EdgeS004G034082F01AtanH6 q11EdgeS004G034082F01AtanH5 q11EdgeS004G034082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0dd8dec9f96fb576 : q11EdgeS004G034082F01AtanH4 = N3.frac (13272401464270769960127647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanH4_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 4 2 = q11EdgeS004G034082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH4 = N3.frac (13272401464270769960127647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dd8dec9f96fb576
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2864727943350106848921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2864727943350106848921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH5) = N3.frac (-2864727943350106848921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2864727943350106848921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272401464270769960127647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH5)) = N3.frac (13272401464270769960127647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272401464270769960127647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272401464270769960127647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH5)) = q11EdgeS004G034082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F01AtanDown ^ 2) 4 1 q11EdgeS004G034082F01AtanH5 q11EdgeS004G034082F01AtanH4 q11EdgeS004G034082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7654b3740ff5634a : q11EdgeS004G034082F01AtanH3 = N3.frac (16046945484478776383980509737332530090202510246935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanH3_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 3 3 = q11EdgeS004G034082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH3 = N3.frac (16046945484478776383980509737332530090202510246935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7654b3740ff5634a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F01AtanH4 = N3.frac (13272401464270769960127647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dd8dec9f96fb576
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2864727943350106848921 : Int) * (13272401464270769960127647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4224646594450816608574774649511875144678246543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH4) = N3.frac (-4224646594450816608574774649511875144678246543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4224646594450816608574774649511875144678246543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16046945484478776383980509737332530090202510246935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH4)) = N3.frac (16046945484478776383980509737332530090202510246935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16046945484478776383980509737332530090202510246935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16046945484478776383980509737332530090202510246935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH4)) = q11EdgeS004G034082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F01AtanDown ^ 2) 3 2 q11EdgeS004G034082F01AtanH4 q11EdgeS004G034082F01AtanH3 q11EdgeS004G034082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc6ac0b70e0a4894 : q11EdgeS004G034082F01AtanH2 = N3.frac (135817373322261582532833830567575639237518718603727821068553559367290187077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanH2_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 2 4 = q11EdgeS004G034082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH2 = N3.frac (135817373322261582532833830567575639237518718603727821068553559367290187077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6ac0b70e0a4894
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F01AtanH3 = N3.frac (16046945484478776383980509737332530090202510246935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7654b3740ff5634a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2864727943350106848921 : Int) * (16046945484478776383980509737332530090202510246935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-45970133134802169016015397925817296239508291138967741362023626448307135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH3) = N3.frac (-45970133134802169016015397925817296239508291138967741362023626448307135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-45970133134802169016015397925817296239508291138967741362023626448307135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135817373322261582532833830567575639237518718603727821068553559367290187077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH3)) = N3.frac (135817373322261582532833830567575639237518718603727821068553559367290187077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135817373322261582532833830567575639237518718603727821068553559367290187077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135817373322261582532833830567575639237518718603727821068553559367290187077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH3)) = q11EdgeS004G034082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F01AtanDown ^ 2) 2 3 q11EdgeS004G034082F01AtanH3 q11EdgeS004G034082F01AtanH2 q11EdgeS004G034082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1c0b35f537ab194 : q11EdgeS004G034082F01AtanH1 = N3.frac (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanH1_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 1 5 = q11EdgeS004G034082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH1 = N3.frac (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1c0b35f537ab194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F01AtanH2 = N3.frac (135817373322261582532833830567575639237518718603727821068553559367290187077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6ac0b70e0a4894
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2864727943350106848921 : Int) * (135817373322261582532833830567575639237518718603727821068553559367290187077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-389079824548696092039793881124526709930327003177422998630694348429838200902580062487133065593917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH2) = N3.frac (-389079824548696092039793881124526709930327003177422998630694348429838200902580062487133065593917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-389079824548696092039793881124526709930327003177422998630694348429838200902580062487133065593917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH2)) = N3.frac (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH2)) = q11EdgeS004G034082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F01AtanDown ^ 2) 1 4 q11EdgeS004G034082F01AtanH2 q11EdgeS004G034082F01AtanH1 q11EdgeS004G034082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7b96cc08f5b3e30 : q11EdgeS004G034082F01AtanH0 = N3.frac (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanH0_exact : hsum (-q11EdgeS004G034082F01AtanDown ^ 2) 0 6 = q11EdgeS004G034082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge8 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (-2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F01AtanH0 = N3.frac (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7b96cc08f5b3e30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F01AtanH1 = N3.frac (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1c0b35f537ab194
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2864727943350106848921 : Int) * (821187769355904293445963975231903983992250260097779047433718935966265079822838871571379004273800009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-784159849870400534589995112787672202663116269871292771223391053306101202596376682143763468947079406497623400023177146763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH1) = N3.frac (-784159849870400534589995112787672202663116269871292771223391053306101202596376682143763468947079406497623400023177146763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-784159849870400534589995112787672202663116269871292771223391053306101202596376682143763468947079406497623400023177146763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH1)) = N3.frac (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F01AtanDown ^ 2)) * q11EdgeS004G034082F01AtanH1)) = q11EdgeS004G034082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F01AtanDown ^ 2) 0 5 q11EdgeS004G034082F01AtanH1 q11EdgeS004G034082F01AtanH0 q11EdgeS004G034082F01AtanH1_exact hBridge33
theorem q11EdgeS004G034082F01AtanP0_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc9ff5415ae650db : q11EdgeS004G034082F01AtanP1 = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanP1_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP1 = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc9ff5415ae650db
  have hBridge2 : q11EdgeS004G034082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge10 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2864727943350106848921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01AtanP0 * (q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2864727943350106848921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2864727943350106848921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F01AtanP0 * (q11EdgeS004G034082F01AtanDown ^ 2)) = q11EdgeS004G034082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01AtanDown ^ 2) 0 q11EdgeS004G034082F01AtanP0 q11EdgeS004G034082F01AtanP1 q11EdgeS004G034082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1313af35cc802ac0 : q11EdgeS004G034082F01AtanP2 = N3.frac (8206666189410932995401911004667391918864241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanP2_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP2 = N3.frac (8206666189410932995401911004667391918864241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1313af35cc802ac0
  have hBridge2 : q11EdgeS004G034082F01AtanP1 = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc9ff5415ae650db
  have hBridge3 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge10 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2864727943350106848921 : Int) * (2864727943350106848921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8206666189410932995401911004667391918864241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01AtanP1 * (q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (8206666189410932995401911004667391918864241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8206666189410932995401911004667391918864241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8206666189410932995401911004667391918864241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F01AtanP1 * (q11EdgeS004G034082F01AtanDown ^ 2)) = q11EdgeS004G034082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01AtanDown ^ 2) 1 q11EdgeS004G034082F01AtanP1 q11EdgeS004G034082F01AtanP2 q11EdgeS004G034082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_309a217d1c9afd8a : q11EdgeS004G034082F01AtanP3 = N3.frac (23509865954552040501349717258876711894688553924579162113696333961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanP3_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP3 = N3.frac (23509865954552040501349717258876711894688553924579162113696333961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_309a217d1c9afd8a
  have hBridge2 : q11EdgeS004G034082F01AtanP2 = N3.frac (8206666189410932995401911004667391918864241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1313af35cc802ac0
  have hBridge3 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge10 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8206666189410932995401911004667391918864241 : Int) * (2864727943350106848921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23509865954552040501349717258876711894688553924579162113696333961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01AtanP2 * (q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (23509865954552040501349717258876711894688553924579162113696333961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23509865954552040501349717258876711894688553924579162113696333961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23509865954552040501349717258876711894688553924579162113696333961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F01AtanP2 * (q11EdgeS004G034082F01AtanDown ^ 2)) = q11EdgeS004G034082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01AtanDown ^ 2) 2 q11EdgeS004G034082F01AtanP2 q11EdgeS004G034082F01AtanP3 q11EdgeS004G034082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_622ffa886458b60d : q11EdgeS004G034082F01AtanP4 = N3.frac (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanP4_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP4 = N3.frac (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_622ffa886458b60d
  have hBridge2 : q11EdgeS004G034082F01AtanP3 = N3.frac (23509865954552040501349717258876711894688553924579162113696333961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_309a217d1c9afd8a
  have hBridge3 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge10 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23509865954552040501349717258876711894688553924579162113696333961 : Int) * (2864727943350106848921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01AtanP3 * (q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F01AtanP3 * (q11EdgeS004G034082F01AtanDown ^ 2)) = q11EdgeS004G034082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01AtanDown ^ 2) 3 q11EdgeS004G034082F01AtanP3 q11EdgeS004G034082F01AtanP4 q11EdgeS004G034082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f283228e9fa9c381 : q11EdgeS004G034082F01AtanP5 = N3.frac (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanP5_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP5 = N3.frac (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f283228e9fa9c381
  have hBridge2 : q11EdgeS004G034082F01AtanP4 = N3.frac (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_622ffa886458b60d
  have hBridge3 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge10 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67349369944420563559787576942691799913614388927483209433853429253381221641955388506081 : Int) * (2864727943350106848921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01AtanP4 * (q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F01AtanP4 * (q11EdgeS004G034082F01AtanDown ^ 2)) = q11EdgeS004G034082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01AtanDown ^ 2) 4 q11EdgeS004G034082F01AtanP4 q11EdgeS004G034082F01AtanP5 q11EdgeS004G034082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_845513d8cf80cad3 : q11EdgeS004G034082F01AtanP6 = N3.frac (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanP6_exact : (q11EdgeS004G034082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G034082F01AtanP6 = N3.frac (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_845513d8cf80cad3
  have hBridge2 : q11EdgeS004G034082F01AtanP5 = N3.frac (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f283228e9fa9c381
  have hBridge3 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53523153339 : Int) * (53523153339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2864727943350106848921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F01AtanDown ^ 2) = (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanDown) := pow_two q11EdgeS004G034082F01AtanDown
  have hBridge10 : (q11EdgeS004G034082F01AtanDown ^ 2) = N3.frac (2864727943350106848921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192937622046805421061586811225103936001023787154852304443767228178557137367657243806609756880103360556788601 : Int) * (2864727943350106848921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F01AtanP5 * (q11EdgeS004G034082F01AtanDown ^ 2)) = N3.frac (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F01AtanP5 * (q11EdgeS004G034082F01AtanDown ^ 2)) = q11EdgeS004G034082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F01AtanDown ^ 2) 5 q11EdgeS004G034082F01AtanP5 q11EdgeS004G034082F01AtanP6 q11EdgeS004G034082F01AtanP5_exact hBridge19
def q11EdgeS004G034082F01AtanSeries : QI := ⟨((835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789 : Rat) / (5005 * 2 ^ 520)), ((835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G034082F01AtanShifted : QI := ⟨((481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461 : Rat) / (477313995361328125 * 2 ^ 520)), ((481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G034082F01AtanPositive : QI := ⟨((2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G034082F01AtanValue : QI := ⟨((1404271001167 : Rat) / 1099511627776), ((1404271001169 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5399cc830eebf936 : q11EdgeS004G034082F01AtanSeries.lo = N3.frac (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d667a38728aa142c : q11EdgeS004G034082F01AtanSeries.hi = N3.frac (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanSeries_exact : atser q11EdgeS004G034082F01AtanRatio = q11EdgeS004G034082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082F01AtanRatio q11EdgeS004G034082F01AtanDown q11EdgeS004G034082F01AtanUp q11EdgeS004G034082F01AtanH0 q11EdgeS004G034082F01AtanP6 q11EdgeS004G034082F01AtanSeries
    q11EdgeS004G034082F01AtanDown_exact q11EdgeS004G034082F01AtanUp_exact q11EdgeS004G034082F01AtanH0_exact q11EdgeS004G034082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F01AtanDown = N3.frac (53523153339) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082F01AtanUp = N3.frac (13380788335) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G034082F01AtanH0 = N3.frac (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7b96cc08f5b3e30
  have hBridge7 : q11EdgeS004G034082F01AtanP6 = N3.frac (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_845513d8cf80cad3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53523153339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53523153339 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (53523153339 : Int) * (993382043213589406482938886108371899414273613969379759668580461214843233273887483250269697543905985696325097809484607802997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (53168939423130070131772338688544246143988850925784805327464399846061396597364826750636979134747631757424348898851217672000084334756983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanH0) = N3.frac (53168939423130070131772338688544246143988850925784805327464399846061396597364826750636979134747631757424348898851217672000084334756983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53523153339 : Int) * (552713797201005126492126366379114073695530130314222752528754186934732334735218208483303276919980582808463231193897720171241949521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) = N3.frac (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) / (13 : Rat)) = N3.frac (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((53168939423130070131772338688544246143988850925784805327464399846061396597364826750636979134747631757424348898851217672000084334756983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanH0) - ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) / (13 : Rat))) = N3.frac (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((53168939423130070131772338688544246143988850925784805327464399846061396597364826750636979134747631757424348898851217672000084334756983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29582985320170346390163170683874216773378805563702796636199160353945949136954560136276711911829300366559964790134395717807896202281780600619 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835604947711925167547327716437682816312806321315278072699348531019723232034800123551201450762786236128783293033150289364651319563989416559689660472129591189419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanH0) + ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) / (13 : Rat))) = N3.frac (835604947711925167547327716437682816312806321315278072699348531019723232034800123551201450762786236128783293033150289364651319563989416559689660472129591189419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13380788335 : Int) * 1099511627776 - (53523153339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G034082F01AtanUp - q11EdgeS004G034082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((835604947711925167547327716437682816312806321315278072699348531019723232034800123551201450762786236128783293033150289364651319563989416559689660472129591189419 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanH0) + ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F01AtanUp - q11EdgeS004G034082F01AtanDown)) = N3.frac (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082F01AtanSeries.lo = N3.frac (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5399cc830eebf936
  have hBridge52 : q11EdgeS004G034082F01AtanSeries.hi = N3.frac (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d667a38728aa142c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanH0) - ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) / (13 : Rat))) = q11EdgeS004G034082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanH0) + ((q11EdgeS004G034082F01AtanDown * q11EdgeS004G034082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F01AtanUp - q11EdgeS004G034082F01AtanDown)) = q11EdgeS004G034082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3d3d83a921808a7e : q11EdgeS004G034082F01AtanShifted.lo = N3.frac (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7de7ae71a918e5d8 : q11EdgeS004G034082F01AtanShifted.hi = N3.frac (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanShifted_exact : atanS q11EdgeS004G034082F01AtanReduced = q11EdgeS004G034082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082F01AtanReduced q11EdgeS004G034082F01AtanRatio q11EdgeS004G034082F01AtanIndex q11EdgeS004G034082F01AtanSeries q11EdgeS004G034082F01AtanShifted
    q11EdgeS004G034082F01AtanIndex_exact q11EdgeS004G034082F01AtanRatio_exact q11EdgeS004G034082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082F01AtanSeries.lo = N3.frac (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5399cc830eebf936
  have hBridge9 : q11EdgeS004G034082F01AtanSeries.hi = N3.frac (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d667a38728aa142c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (835604947711925144768429019906516095887164894732131157197668246968569822161446651012820615307774931195715120924589007113478431160504713847609584715158528712789 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G034082F01AtanSeries.lo) = N3.frac (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (835604947727549519041659257555747710447921118675549806403386711629773312617725109103994377691488368174616070348805223154913959711581133677964498340087573520299 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G034082F01AtanSeries.hi) = N3.frac (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082F01AtanShifted.lo = N3.frac (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d3d83a921808a7e
  have hBridge21 : q11EdgeS004G034082F01AtanShifted.hi = N3.frac (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7de7ae71a918e5d8
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G034082F01AtanSeries.lo) = q11EdgeS004G034082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G034082F01AtanSeries.hi) = q11EdgeS004G034082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1f74052d095bba1c : q11EdgeS004G034082F01AtanPositive.lo = N3.frac (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_934b031ea67a9a1a : q11EdgeS004G034082F01AtanPositive.hi = N3.frac (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F01AtanPositive_exact : atanP q11EdgeS004G034082F01AtanMagnitude = q11EdgeS004G034082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082F01AtanMagnitude q11EdgeS004G034082F01AtanReduced q11EdgeS004G034082F01AtanShifted q11EdgeS004G034082F01AtanPositive
    q11EdgeS004G034082F01AtanReduced_exact q11EdgeS004G034082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F01AtanMagnitude = N3.frac (45811556769318818831) (13851520710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13851520710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13851520709999999999 rfl
  have hInt7 : (1 : Int) * 13851520710000000000 < (45811556769318818831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31960036059318818830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082F01AtanShifted.lo = N3.frac (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d3d83a921808a7e
  have hBridge24 : q11EdgeS004G034082F01AtanShifted.hi = N3.frac (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7de7ae71a918e5d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (481045880665697324661718405506322899035567535207749034776111999940040392911672919559194816708029081854471985510943953681123960067255162246408398290271053159108777987252486587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F01AtanShifted.hi) = N3.frac (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (481045880664207268213011916902904041825003814748495626128751008620534631380768364457380794070030624373109226833868873182514713184855528693396436432011124779116108594514427461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F01AtanShifted.lo) = N3.frac (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082F01AtanPositive.lo = N3.frac (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f74052d095bba1c
  have hBridge46 : q11EdgeS004G034082F01AtanPositive.hi = N3.frac (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934b031ea67a9a1a
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F01AtanShifted.hi) = q11EdgeS004G034082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F01AtanShifted.lo) = q11EdgeS004G034082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082F01AtanValue_exact : atanI q11EdgeS004G034082F01AtanArgument = q11EdgeS004G034082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082F01AtanArgument q11EdgeS004G034082F01AtanMagnitude q11EdgeS004G034082F01AtanPositive q11EdgeS004G034082F01AtanValue
    q11EdgeS004G034082F01AtanMagnitude_exact q11EdgeS004G034082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F01AtanArgument = N3.frac (45811556769318818831) (13851520710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13851520710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13851520709999999999 rfl
  have hInt7 : (0 : Int) * 13851520710000000000 ≤ (45811556769318818831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45811556769318818831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F01AtanPositive.lo = N3.frac (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f74052d095bba1c
  have hBridge10 : q11EdgeS004G034082F01AtanPositive.hi = N3.frac (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934b031ea67a9a1a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1404271001167 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105637454055247110312638648978583363753358410563640385092308463493653585847538360491796183850295728621322199957685099998082017686100446216055802868563742230328577462766665728 rfl
  have hInt13 : (2092440005829913445335278108700943596178813888562465027211419369690250401997738375175094733036402846088492106266595279031123730539381737243269798596241718412389546427430403653 : Int) * 1099511627776 < ((1404271001167 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1532694545196771895628962794283630011931070933480913542044078866238461379253001254227280497358819302032696585448158715542031219215115193007135125189918945769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G034082F01AtanPositive.lo) = N3.frac (1404271001167) 1099511627776 := root129_rdn_cert (1404271001167 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1404271001169 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105639855205450655044776974423699145180614371512618021191144193884600386804519023405235794930192127323983004158069691378951945639636326010564106786394696579257458715938258943 rfl
  have hInt17 : (2092440005831403501792176257300622548419085616238029502737202507729978933164324866925569330499904001643450248349715934683003071348810589873982326639007724988498170460460876219 : Int) * 1099511627776 ≤ (1404271001169 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1532692144046568350896824468838514230503814972531935905945243135847514578296020591313840886278922903330035781247774124161161291261579313212626821272087991420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G034082F01AtanPositive.hi) = N3.frac (1404271001169) 1099511627776 := root129_rup_cert (1404271001169 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082F01AtanValue.lo = N3.frac (1404271001167) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082F01AtanValue.hi = N3.frac (1404271001169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1404271001167 : Int) * 1099511627776 = (1404271001167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082F01AtanPositive.lo) = q11EdgeS004G034082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1404271001169 : Int) * 1099511627776 = (1404271001169 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082F01AtanPositive.hi) = q11EdgeS004G034082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082F01 : EV := ⟨⟨((1106613560947 : Rat) / 549755813888), ((2213227122139 : Rat) / 1099511627776)⟩, ⟨((168922399947 : Rat) / 137438953472), ((675689599825 : Rat) / 549755813888)⟩, ⟨((1404271001167 : Rat) / 1099511627776), ((1404271001169 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082F01AtU_exact : edge q11EdgeS004G034082F01U q11EdgeS004G034082Y = q11EdgeS004G034082F01 := by
  refine q11Edge082_exact q11EdgeS004G034082F01U q11EdgeS004G034082Y q11EdgeS004G034082F01LogArgument q11EdgeS004G034082F01AtanArgument q11EdgeS004G034082F01LogValue q11EdgeS004G034082F01AtanValue q11EdgeS004G034082F01
    q11EdgeS004G034082F01LogArgument_exact q11EdgeS004G034082F01AtanArgument_exact q11EdgeS004G034082F01LogValue_exact q11EdgeS004G034082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F01U = N3.frac (870419578617057557789) (266039101064644805000) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (266039101064644805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266039101064644804999 rfl
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (870419578617057557789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870419578617057557789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082F01LogValue.lo = N3.frac (168922399947) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G034082F01LogValue.hi = N3.frac (675689599825) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (168922399947 : Int) * (137438953472 : Int) = (168922399947 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) = N3.frac (168922399947) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (675689599825 : Int) * (549755813888 : Int) = (675689599825 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) = N3.frac (675689599825) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082F01AtanValue.lo = N3.frac (1404271001167) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082F01AtanValue.hi = N3.frac (1404271001169) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((168922399947 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (31483446475 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) - (1 : Rat)) = N3.frac (31483446475) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1462565425318256920744060518400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (870419578617057557789 : Int) * (31483446475 : Int) * (1462565425318256920744060518400 : Int) = (1096152328567287445705768033751 : Int) * 266039101064644805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) - (1 : Rat))) = N3.frac (1096152328567287445705768033751) (1462565425318256920744060518400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (1404271001167 : Int) * (457051695411955287732518912 : Int) = (577460137886289935473171875 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.lo) = N3.frac (577460137886289935473171875) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1462565425318256920744060518400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1462565425318256920744060518400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1096152328567287445705768033751 : Int) * 457051695411955287732518912 + (577460137886289935473171875 : Int) * 1462565425318256920744060518400) * (1462565425318256920744060518400 : Int) = (2944024769803415239219918033751 : Int) * 1462565425318256920744060518400 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.lo)) = N3.frac (2944024769803415239219918033751) (1462565425318256920744060518400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((675689599825 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (125933785937 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) - (1 : Rat)) = N3.frac (125933785937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (870419578617057557789 : Int) * (125933785937 : Int) * (146256542531825692074406051840000 : Int) = (109615232888934268979407933013293 : Int) * 266039101064644805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) - (1 : Rat))) = N3.frac (109615232888934268979407933013293) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (1404271001169 : Int) * (457051695411955287732518912 : Int) = (577460137887112369515328125 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.hi) = N3.frac (577460137887112369515328125) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((109615232888934268979407933013293 : Int) * 457051695411955287732518912 + (577460137887112369515328125 : Int) * 146256542531825692074406051840000) * (146256542531825692074406051840000 : Int) = (294402477012810227224312933013293 : Int) * 146256542531825692074406051840000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.hi)) = N3.frac (294402477012810227224312933013293) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1462565425318256920744060518400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2213227121894 : Int) * 1462565425318256920744060518400 ≤ (2944024769803415239219918033751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617017527512587597469687218176 rfl
  have hInt80 : (2944024769803415239219918033751 : Int) * 1099511627776 < ((2213227121894 : Int)+1) * 1462565425318256920744060518400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 845547897805669323274373300223 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.lo))) = N3.frac (2213227121894) 1099511627776 := root129_rdn_cert (2213227121894 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (146256542531825692074406051840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2213227122139 : Int)-1) * 146256542531825692074406051840000 < (294402477012810227224312933013293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74822194696881781160595442106367 rfl
  have hInt84 : (294402477012810227224312933013293 : Int) * 1099511627776 ≤ (2213227122139 : Int) * 146256542531825692074406051840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71434347834943910913810609733632 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.hi))) = N3.frac (2213227122139) 1099511627776 := root129_rup_cert (2213227122139 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082F01.g.lo = N3.frac (1106613560947) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2213227121894 : Int) * 549755813888 = (1106613560947 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.lo))) = q11EdgeS004G034082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082F01.g.hi = N3.frac (2213227122139) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2213227122139 : Int) * 1099511627776 = (2213227122139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F01AtanValue.hi))) = q11EdgeS004G034082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082F01.l.lo = N3.frac (168922399947) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (168922399947 : Int) * 137438953472 = (168922399947 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.lo) = q11EdgeS004G034082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082F01.l.hi = N3.frac (675689599825) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (675689599825 : Int) * 549755813888 = (675689599825 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F01LogValue.hi) = q11EdgeS004G034082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082F01.a.lo = N3.frac (1404271001167) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1404271001167 : Int) * 1099511627776 = (1404271001167 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082F01AtanValue.lo = q11EdgeS004G034082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082F01.a.hi = N3.frac (1404271001169) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1404271001169 : Int) * 1099511627776 = (1404271001169 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082F01AtanValue.hi = q11EdgeS004G034082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082F01_exact : edge (q11EdgeS004G034082X + frequencyEdge 1) q11EdgeS004G034082Y = q11EdgeS004G034082F01 := by
  rw [q11EdgeS004G034082F01U_exact]
  exact q11EdgeS004G034082F01AtU_exact

end Li2Lean.P0.Q11Data
end
