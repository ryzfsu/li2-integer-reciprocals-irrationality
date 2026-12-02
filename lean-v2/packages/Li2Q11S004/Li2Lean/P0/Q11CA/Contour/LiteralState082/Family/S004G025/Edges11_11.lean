/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082F02U : Rat := ((26764902925210620848909 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082F02LogArgument : Rat := ((741276119816683891812307815459645147806490281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082F02AtanArgument : Rat := ((26764902925210620848909 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082F02U_exact : q11EdgeS004G025082X + frequencyEdge 2 = q11EdgeS004G025082F02U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 2 + (5 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (26764902925210620848909 : Int) * 5950252330075164205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G025082X + frequencyEdge 2) = N3.frac (26764902925210620848909) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082F02U = N3.frac (26764902925210620848909) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26764902925210620848909 : Int) * 5950252330075164205000 = (26764902925210620848909 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X + frequencyEdge 2) = q11EdgeS004G025082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082F02LogArgument_exact : q11EdgeS004G025082F02U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082F02LogArgument := by
  have hBridge1 : q11EdgeS004G025082F02U = N3.frac (26764902925210620848909) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26764902925210620848909 : Int) * (26764902925210620848909 : Int) * (35405502791564920871873344957713282025000000 : Int) = (716360028595948048775105315459645147806490281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082F02U * q11EdgeS004G025082F02U) = N3.frac (716360028595948048775105315459645147806490281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02U ^ 2) = (q11EdgeS004G025082F02U * q11EdgeS004G025082F02U) := pow_two q11EdgeS004G025082F02U
  have hBridge8 : (q11EdgeS004G025082F02U ^ 2) = N3.frac (716360028595948048775105315459645147806490281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((716360028595948048775105315459645147806490281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (741276119816683891812307815459645147806490281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082F02U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (741276119816683891812307815459645147806490281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082F02LogArgument = N3.frac (741276119816683891812307815459645147806490281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (741276119816683891812307815459645147806490281 : Int) * 35405502791564920871873344957713282025000000 = (741276119816683891812307815459645147806490281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082F02U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082F02AtanArgument_exact : q11EdgeS004G025082F02U / q11EdgeS004G025082Y = q11EdgeS004G025082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G025082F02U = N3.frac (26764902925210620848909) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26764902925210620848909 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (26764902925210620848909 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082F02U / q11EdgeS004G025082Y) = N3.frac (26764902925210620848909) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082F02AtanArgument = N3.frac (26764902925210620848909) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26764902925210620848909 : Int) * 4991602069550000000000 = (26764902925210620848909 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082F02U / q11EdgeS004G025082Y) = q11EdgeS004G025082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082F02LogK : Int := 4
def q11EdgeS004G025082F02LogDown : Rat := ((719381212725 : Rat) / 549755813888)
def q11EdgeS004G025082F02LogUp : Rat := ((1438762425451 : Rat) / 1099511627776)
def q11EdgeS004G025082F02LogY : Rat := ((169625398837 : Rat) / 1269137026613)
theorem q11EdgeS004G025082F02LogK_exact : logRed q11EdgeS004G025082F02LogArgument = q11EdgeS004G025082F02LogK := by
  have hBridge1 : q11EdgeS004G025082F02LogArgument = N3.frac (741276119816683891812307815459645147806490281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15116601435106533555579685454970983371796121 : Int) * 741276119816683891812307815459645147806490281 + (-316492487696029149847163277728907373389145604 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082F02LogArgument.num = (741276119816683891812307815459645147806490281 : Int) ∧ q11EdgeS004G025082F02LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (15116601435106533555579685454970983371796121) (-316492487696029149847163277728907373389145604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 741276119816683891812307815459645147806490281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (741276119816683891812307815459645147806490281 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 741276119816683891812307815459645147806490281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1132976089330077467899947038646825024800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (741276119816683891812307815459645147806490281 : Int) * 1 * (1132976089330077467899947038646825024800000000 : Int) = (741276119816683891812307815459645147806490281 : Int) * 35405502791564920871873344957713282025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082F02LogArgument / pow2z (5 : Int)) = N3.frac (741276119816683891812307815459645147806490281) (1132976089330077467899947038646825024800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1132976089330077467899947038646825024800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132976089330077467899947038646825024799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (741276119816683891812307815459645147806490281 : Int) * 3 ≤ (4 : Int) * 1132976089330077467899947038646825024800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2308075997870258196162864708208364655780529157 rfl
  have hBridge42 : (q11EdgeS004G025082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1132976089330077467899947038646825024800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132976089330077467899947038646825024799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (741276119816683891812307815459645147806490281 : Int) * 3 < (2 : Int) * 1132976089330077467899947038646825024800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42123819210103260362970630914714606180529156 rfl
  have hBridge46 : (q11EdgeS004G025082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G025082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 741276119816683891812307815459645147806490281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G025082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G025082F02LogDown_exact : rdn (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK) = q11EdgeS004G025082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogArgument = N3.frac (741276119816683891812307815459645147806490281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (566488044665038733949973519323412512400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741276119816683891812307815459645147806490281 : Int) * 1 * (566488044665038733949973519323412512400000000 : Int) = (741276119816683891812307815459645147806490281 : Int) * 35405502791564920871873344957713282025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK) = N3.frac (741276119816683891812307815459645147806490281) (566488044665038733949973519323412512400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (566488044665038733949973519323412512400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1438762425450 : Int) * 566488044665038733949973519323412512400000000 ≤ (741276119816683891812307815459645147806490281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420254932928085222175624792552044139833645056 rfl
  have hInt18 : (741276119816683891812307815459645147806490281 : Int) * 1099511627776 < ((1438762425450 : Int)+1) * 566488044665038733949973519323412512400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146233111736953511774348726771368372566354943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK)) = N3.frac (1438762425450) 1099511627776 := root129_rdn_cert (1438762425450 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F02LogDown = N3.frac (719381212725) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1438762425450 : Int) * 549755813888 = (719381212725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK)) = q11EdgeS004G025082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F02LogUp_exact : rup (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK) = q11EdgeS004G025082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogArgument = N3.frac (741276119816683891812307815459645147806490281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (566488044665038733949973519323412512400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741276119816683891812307815459645147806490281 : Int) * 1 * (566488044665038733949973519323412512400000000 : Int) = (741276119816683891812307815459645147806490281 : Int) * 35405502791564920871873344957713282025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK) = N3.frac (741276119816683891812307815459645147806490281) (566488044665038733949973519323412512400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (566488044665038733949973519323412512400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1438762425451 : Int)-1) * 566488044665038733949973519323412512400000000 < (741276119816683891812307815459645147806490281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420254932928085222175624792552044139833645055 rfl
  have hInt18 : (741276119816683891812307815459645147806490281 : Int) * 1099511627776 ≤ (1438762425451 : Int) * 566488044665038733949973519323412512400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146233111736953511774348726771368372566354944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK)) = N3.frac (1438762425451) 1099511627776 := root129_rup_cert (1438762425451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F02LogUp = N3.frac (1438762425451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1438762425451 : Int) * 1099511627776 = (1438762425451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082F02LogArgument / pow2z q11EdgeS004G025082F02LogK)) = q11EdgeS004G025082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F02LogY_exact : logCoordinate q11EdgeS004G025082F02LogDown = q11EdgeS004G025082F02LogY := by
  have hBridge1 : q11EdgeS004G025082F02LogDown = N3.frac (719381212725) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((719381212725 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (169625398837 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082F02LogDown - (1 : Rat)) = N3.frac (169625398837) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((719381212725 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1269137026613 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082F02LogDown + (1 : Rat)) = N3.frac (1269137026613) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169625398837 : Int) * 549755813888 * (1269137026613 : Int) = (169625398837 : Int) * 549755813888 * (1269137026613 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082F02LogDown - (1 : Rat)) / (q11EdgeS004G025082F02LogDown + (1 : Rat))) = N3.frac (169625398837) (1269137026613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082F02LogDown = ((q11EdgeS004G025082F02LogDown - (1 : Rat)) / (q11EdgeS004G025082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082F02LogDown = N3.frac (169625398837) (1269137026613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt23 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169625398837 : Int) * 1269137026613 = (169625398837 : Int) * 1269137026613 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082F02LogDown = q11EdgeS004G025082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082F02LogH0 : Rat := ((37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092 : Rat) / 37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785)
def q11EdgeS004G025082F02LogH1 : Rat := ((7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403 : Rat) / 23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265)
def q11EdgeS004G025082F02LogH2 : Rat := ((2933376525399748041070050180881087222077778489726623182375021299418651229792 : Rat) / 14479525397805336657697738608801741419593808933392259828841960656054732995185)
def q11EdgeS004G025082F02LogH3 : Rat := ((260464585892214065816845688085549035333414995922879 : Rat) / 1797907289864461839794471091244019766279380407147173)
def q11EdgeS004G025082F02LogH4 : Rat := ((17976751698896455261342580 : Rat) / 159460170439688580354925131)
def q11EdgeS004G025082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F02LogP1 : Rat := ((28772775930611320952569 : Rat) / 1610708792320086670251769)
def q11EdgeS004G025082F02LogP2 : Rat := ((827872634753166166479537703035389869547699761 : Rat) / 2594382813657232092055513840178960701701847629361)
def q11EdgeS004G025082F02LogP3 : Rat := ((23820193818837676853855928614505166602554240447937745193077333636009 : Rat) / 4178795208601828761240328602828785402480175738352744539348329193666589609)
def q11EdgeS004G025082F02LogP4 : Rat := ((685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121 : Rat) / 6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321)
def q11EdgeS004G025082F02LogP5 : Rat := ((19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849 : Rat) / 10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849)
def q11EdgeS004G025082F02LogP6 : Rat := ((567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081 : Rat) / 17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881)
theorem q11EdgeS004G025082F02LogH6_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 6 0 = q11EdgeS004G025082F02LogH6 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082F02LogH5_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 5 1 = q11EdgeS004G025082F02LogH5 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28772775930611320952569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1610708792320086670251769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH6)) = q11EdgeS004G025082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 5 0 q11EdgeS004G025082F02LogH6 q11EdgeS004G025082F02LogH5 q11EdgeS004G025082F02LogH6_exact hBridge32
theorem q11EdgeS004G025082F02LogH4_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 4 2 = q11EdgeS004G025082F02LogH4 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH4 = N3.frac (17976751698896455261342580) (159460170439688580354925131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17717796715520953372769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28772775930611320952569 : Int) * (1 : Int) * (17717796715520953372769459 : Int) = (28772775930611320952569 : Int) * 1610708792320086670251769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH5) = N3.frac (28772775930611320952569) (17717796715520953372769459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17717796715520953372769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159460170439688580354925131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17717796715520953372769459 + (28772775930611320952569 : Int) * 9) * (159460170439688580354925131 : Int) = (17976751698896455261342580 : Int) * 9 * 17717796715520953372769459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH5)) = N3.frac (17976751698896455261342580) (159460170439688580354925131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159460170439688580354925131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159460170439688580354925131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17976751698896455261342580 : Int) * 159460170439688580354925131 = (17976751698896455261342580 : Int) * 159460170439688580354925131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH5)) = q11EdgeS004G025082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 4 1 q11EdgeS004G025082F02LogH5 q11EdgeS004G025082F02LogH4 q11EdgeS004G025082F02LogH5_exact hBridge32
theorem q11EdgeS004G025082F02LogH3_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 3 3 = q11EdgeS004G025082F02LogH3 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH3 = N3.frac (260464585892214065816845688085549035333414995922879) (1797907289864461839794471091244019766279380407147173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F02LogH4 = N3.frac (17976751698896455261342580) (159460170439688580354925131) := rfl
  have hInt19 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159460170439688580354925131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256843898552065977113495870177717109468482915306739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28772775930611320952569 : Int) * (17976751698896455261342580 : Int) * (256843898552065977113495870177717109468482915306739 : Int) = (517241048592584100478545415404560837847440088020 : Int) * 1610708792320086670251769 * 159460170439688580354925131 := rfl
  have hBridge23 : ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH4) = N3.frac (517241048592584100478545415404560837847440088020) (256843898552065977113495870177717109468482915306739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256843898552065977113495870177717109468482915306739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1797907289864461839794471091244019766279380407147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256843898552065977113495870177717109468482915306739 + (517241048592584100478545415404560837847440088020 : Int) * 7) * (1797907289864461839794471091244019766279380407147173 : Int) = (260464585892214065816845688085549035333414995922879 : Int) * 7 * 256843898552065977113495870177717109468482915306739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH4)) = N3.frac (260464585892214065816845688085549035333414995922879) (1797907289864461839794471091244019766279380407147173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1797907289864461839794471091244019766279380407147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1797907289864461839794471091244019766279380407147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260464585892214065816845688085549035333414995922879 : Int) * 1797907289864461839794471091244019766279380407147173 = (260464585892214065816845688085549035333414995922879 : Int) * 1797907289864461839794471091244019766279380407147173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH4)) = q11EdgeS004G025082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 3 2 q11EdgeS004G025082F02LogH4 q11EdgeS004G025082F02LogH3 q11EdgeS004G025082F02LogH4_exact hBridge32
theorem q11EdgeS004G025082F02LogH2_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 2 4 = q11EdgeS004G025082F02LogH2 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH2 = N3.frac (2933376525399748041070050180881087222077778489726623182375021299418651229792) (14479525397805336657697738608801741419593808933392259828841960656054732995185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F02LogH3 = N3.frac (260464585892214065816845688085549035333414995922879) (1797907289864461839794471091244019766279380407147173) := rfl
  have hInt19 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1797907289864461839794471091244019766279380407147173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2895905079561067331539547721760348283918761786678451965768392131210946599037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28772775930611320952569 : Int) * (260464585892214065816845688085549035333414995922879 : Int) * (2895905079561067331539547721760348283918761786678451965768392131210946599037 : Int) = (7494289167736141906100491824147787631803340609634243321325833641540926151 : Int) * 1610708792320086670251769 * 1797907289864461839794471091244019766279380407147173 := rfl
  have hBridge23 : ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH3) = N3.frac (7494289167736141906100491824147787631803340609634243321325833641540926151) (2895905079561067331539547721760348283918761786678451965768392131210946599037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2895905079561067331539547721760348283918761786678451965768392131210946599037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14479525397805336657697738608801741419593808933392259828841960656054732995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2895905079561067331539547721760348283918761786678451965768392131210946599037 + (7494289167736141906100491824147787631803340609634243321325833641540926151 : Int) * 5) * (14479525397805336657697738608801741419593808933392259828841960656054732995185 : Int) = (2933376525399748041070050180881087222077778489726623182375021299418651229792 : Int) * 5 * 2895905079561067331539547721760348283918761786678451965768392131210946599037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH3)) = N3.frac (2933376525399748041070050180881087222077778489726623182375021299418651229792) (14479525397805336657697738608801741419593808933392259828841960656054732995185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14479525397805336657697738608801741419593808933392259828841960656054732995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14479525397805336657697738608801741419593808933392259828841960656054732995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2933376525399748041070050180881087222077778489726623182375021299418651229792 : Int) * 14479525397805336657697738608801741419593808933392259828841960656054732995185 = (2933376525399748041070050180881087222077778489726623182375021299418651229792 : Int) * 14479525397805336657697738608801741419593808933392259828841960656054732995185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH3)) = q11EdgeS004G025082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 2 3 q11EdgeS004G025082F02LogH3 q11EdgeS004G025082F02LogH2 q11EdgeS004G025082F02LogH3_exact hBridge32
theorem q11EdgeS004G025082F02LogH1_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 1 5 = q11EdgeS004G025082F02LogH1 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH1 = N3.frac (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403) (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F02LogH2 = N3.frac (2933376525399748041070050180881087222077778489726623182375021299418651229792) (14479525397805336657697738608801741419593808933392259828841960656054732995185) := rfl
  have hInt19 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14479525397805336657697738608801741419593808933392259828841960656054732995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28772775930611320952569 : Int) * (2933376525399748041070050180881087222077778489726623182375021299418651229792 : Int) * (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) = (84401385485442138595915908684327027426262926509394897375767070541399507330176430542281628751735648 : Int) * 1610708792320086670251769 * 14479525397805336657697738608801741419593808933392259828841960656054732995185 := rfl
  have hBridge23 : ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH2) = N3.frac (84401385485442138595915908684327027426262926509394897375767070541399507330176430542281628751735648) (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 + (84401385485442138595915908684327027426262926509394897375767070541399507330176430542281628751735648 : Int) * 3) * (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) = (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403 : Int) * 3 * 23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH2)) = N3.frac (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403) (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403 : Int) * 23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 = (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403 : Int) * 23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH2)) = q11EdgeS004G025082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 1 4 q11EdgeS004G025082F02LogH2 q11EdgeS004G025082F02LogH1 q11EdgeS004G025082F02LogH2_exact hBridge32
theorem q11EdgeS004G025082F02LogH0_exact : hsum (q11EdgeS004G025082F02LogY ^ 2) 0 6 = q11EdgeS004G025082F02LogH0 := by
  have hBridge1 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt2 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge6 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge8 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F02LogH0 = N3.frac (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092) (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F02LogH1 = N3.frac (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403) (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265) := rfl
  have hInt19 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28772775930611320952569 : Int) * (7858501007774460915423606976879748464840927316769833557588985450863224666020929624242993880556646403 : Int) * (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) = (226110888647177818217863254499672912294885486969726223428247657272266469097473281214805730382400708880345806677046067459307 : Int) * 1610708792320086670251769 * 23322298866867056330483073204586264312243993170781315980639655140965475476072259581102136755414732265 := rfl
  have hBridge23 : ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH1) = N3.frac (226110888647177818217863254499672912294885486969726223428247657272266469097473281214805730382400708880345806677046067459307) (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 + (226110888647177818217863254499672912294885486969726223428247657272266469097473281214805730382400708880345806677046067459307 : Int) * 1) * (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) = (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092 : Int) * 1 * 37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH1)) = N3.frac (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092) (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092 : Int) * 37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 = (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092 : Int) * 37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F02LogY ^ 2) * q11EdgeS004G025082F02LogH1)) = q11EdgeS004G025082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 0 5 q11EdgeS004G025082F02LogH1 q11EdgeS004G025082F02LogH0 q11EdgeS004G025082F02LogH1_exact hBridge32
theorem q11EdgeS004G025082F02LogP0_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F02LogP0 := by
  have hBridge1 : q11EdgeS004G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082F02LogP1_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F02LogP1 := by
  have hBridge1 : q11EdgeS004G025082F02LogP1 = N3.frac (28772775930611320952569) (1610708792320086670251769) := rfl
  have hBridge2 : q11EdgeS004G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt4 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge8 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge10 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28772775930611320952569 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1 * 1610708792320086670251769 := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogP0 * (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28772775930611320952569 : Int) * 1610708792320086670251769 = (28772775930611320952569 : Int) * 1610708792320086670251769 := rfl
  have hBridge19 : (q11EdgeS004G025082F02LogP0 * (q11EdgeS004G025082F02LogY ^ 2)) = q11EdgeS004G025082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 0 q11EdgeS004G025082F02LogP0 q11EdgeS004G025082F02LogP1 q11EdgeS004G025082F02LogP0_exact hBridge19
theorem q11EdgeS004G025082F02LogP2_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F02LogP2 := by
  have hBridge1 : q11EdgeS004G025082F02LogP2 = N3.frac (827872634753166166479537703035389869547699761) (2594382813657232092055513840178960701701847629361) := rfl
  have hBridge2 : q11EdgeS004G025082F02LogP1 = N3.frac (28772775930611320952569) (1610708792320086670251769) := rfl
  have hBridge3 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt4 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge8 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge10 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge9.trans hBridge8
  have hInt11 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2594382813657232092055513840178960701701847629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28772775930611320952569 : Int) * (28772775930611320952569 : Int) * (2594382813657232092055513840178960701701847629361 : Int) = (827872634753166166479537703035389869547699761 : Int) * 1610708792320086670251769 * 1610708792320086670251769 := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogP1 * (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (827872634753166166479537703035389869547699761) (2594382813657232092055513840178960701701847629361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2594382813657232092055513840178960701701847629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2594382813657232092055513840178960701701847629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (827872634753166166479537703035389869547699761 : Int) * 2594382813657232092055513840178960701701847629361 = (827872634753166166479537703035389869547699761 : Int) * 2594382813657232092055513840178960701701847629361 := rfl
  have hBridge19 : (q11EdgeS004G025082F02LogP1 * (q11EdgeS004G025082F02LogY ^ 2)) = q11EdgeS004G025082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 1 q11EdgeS004G025082F02LogP1 q11EdgeS004G025082F02LogP2 q11EdgeS004G025082F02LogP1_exact hBridge19
theorem q11EdgeS004G025082F02LogP3_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F02LogP3 := by
  have hBridge1 : q11EdgeS004G025082F02LogP3 = N3.frac (23820193818837676853855928614505166602554240447937745193077333636009) (4178795208601828761240328602828785402480175738352744539348329193666589609) := rfl
  have hBridge2 : q11EdgeS004G025082F02LogP2 = N3.frac (827872634753166166479537703035389869547699761) (2594382813657232092055513840178960701701847629361) := rfl
  have hBridge3 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt4 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge8 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge10 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge9.trans hBridge8
  have hInt11 : (2594382813657232092055513840178960701701847629361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4178795208601828761240328602828785402480175738352744539348329193666589609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (827872634753166166479537703035389869547699761 : Int) * (28772775930611320952569 : Int) * (4178795208601828761240328602828785402480175738352744539348329193666589609 : Int) = (23820193818837676853855928614505166602554240447937745193077333636009 : Int) * 2594382813657232092055513840178960701701847629361 * 1610708792320086670251769 := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogP2 * (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (23820193818837676853855928614505166602554240447937745193077333636009) (4178795208601828761240328602828785402480175738352744539348329193666589609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4178795208601828761240328602828785402480175738352744539348329193666589609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4178795208601828761240328602828785402480175738352744539348329193666589609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23820193818837676853855928614505166602554240447937745193077333636009 : Int) * 4178795208601828761240328602828785402480175738352744539348329193666589609 = (23820193818837676853855928614505166602554240447937745193077333636009 : Int) * 4178795208601828761240328602828785402480175738352744539348329193666589609 := rfl
  have hBridge19 : (q11EdgeS004G025082F02LogP2 * (q11EdgeS004G025082F02LogY ^ 2)) = q11EdgeS004G025082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 2 q11EdgeS004G025082F02LogP2 q11EdgeS004G025082F02LogP3 q11EdgeS004G025082F02LogP2_exact hBridge19
theorem q11EdgeS004G025082F02LogP4_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F02LogP4 := by
  have hBridge1 : q11EdgeS004G025082F02LogP4 = N3.frac (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121) (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321) := rfl
  have hBridge2 : q11EdgeS004G025082F02LogP3 = N3.frac (23820193818837676853855928614505166602554240447937745193077333636009) (4178795208601828761240328602828785402480175738352744539348329193666589609) := rfl
  have hBridge3 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt4 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge8 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge10 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge9.trans hBridge8
  have hInt11 : (4178795208601828761240328602828785402480175738352744539348329193666589609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23820193818837676853855928614505166602554240447937745193077333636009 : Int) * (28772775930611320952569 : Int) * (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 : Int) = (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121 : Int) * 4178795208601828761240328602828785402480175738352744539348329193666589609 * 1610708792320086670251769 := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogP3 * (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121) (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121 : Int) * 6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 = (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121 : Int) * 6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 := rfl
  have hBridge19 : (q11EdgeS004G025082F02LogP3 * (q11EdgeS004G025082F02LogY ^ 2)) = q11EdgeS004G025082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 3 q11EdgeS004G025082F02LogP3 q11EdgeS004G025082F02LogP4 q11EdgeS004G025082F02LogP3_exact hBridge19
theorem q11EdgeS004G025082F02LogP5_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F02LogP5 := by
  have hBridge1 : q11EdgeS004G025082F02LogP5 = N3.frac (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849) (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849) := rfl
  have hBridge2 : q11EdgeS004G025082F02LogP4 = N3.frac (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121) (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321) := rfl
  have hBridge3 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt4 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge8 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge10 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge9.trans hBridge8
  have hInt11 : (6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (685373099373149272733454044957918715763919888917901076728972279513781172886217646199457121 : Int) * (28772775930611320952569 : Int) * (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 : Int) = (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849 : Int) * 6730822183800016256993671920515516396030012459099946891959496433179069401463855578961655629268321 * 1610708792320086670251769 := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogP4 * (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849) (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849 : Int) * 10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 = (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849 : Int) * 10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 := rfl
  have hBridge19 : (q11EdgeS004G025082F02LogP4 * (q11EdgeS004G025082F02LogY ^ 2)) = q11EdgeS004G025082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 4 q11EdgeS004G025082F02LogP4 q11EdgeS004G025082F02LogP5 q11EdgeS004G025082F02LogP4_exact hBridge19
theorem q11EdgeS004G025082F02LogP6_exact : (q11EdgeS004G025082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F02LogP6 := by
  have hBridge1 : q11EdgeS004G025082F02LogP6 = N3.frac (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081) (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881) := rfl
  have hBridge2 : q11EdgeS004G025082F02LogP5 = N3.frac (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849) (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849) := rfl
  have hBridge3 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hInt4 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge8 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge10 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge9.trans hBridge8
  have hInt11 : (10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19720086617132230418776093360715186193025886763145730509643152690493421127060491750080816476702006679780390293849 : Int) * (28772775930611320952569 : Int) * (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 : Int) = (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081 : Int) * 10841394470989772615751926370777982380623051076033743821216128417453467112530926147150308734706689025097080481506325909849 * 1610708792320086670251769 := rfl
  have hBridge15 : (q11EdgeS004G025082F02LogP5 * (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081) (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081 : Int) * 17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 = (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081 : Int) * 17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 := rfl
  have hBridge19 : (q11EdgeS004G025082F02LogP5 * (q11EdgeS004G025082F02LogY ^ 2)) = q11EdgeS004G025082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02LogY ^ 2) 5 q11EdgeS004G025082F02LogP5 q11EdgeS004G025082F02LogP6 q11EdgeS004G025082F02LogP5_exact hBridge19
def q11EdgeS004G025082F02LogPositive : QI := ⟨((836042784837 : Rat) / 274877906944), ((3344171139369 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F02LogPositive_exact : logPos q11EdgeS004G025082F02LogArgument q11EdgeS004G025082F02LogK = q11EdgeS004G025082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082F02LogArgument q11EdgeS004G025082F02LogK q11EdgeS004G025082F02LogDown q11EdgeS004G025082F02LogUp q11EdgeS004G025082F02LogY q11EdgeS004G025082F02LogH0 q11EdgeS004G025082F02LogP6 q11EdgeS004G025082F02LogPositive
    q11EdgeS004G025082F02LogDown_exact q11EdgeS004G025082F02LogUp_exact q11EdgeS004G025082F02LogY_exact q11EdgeS004G025082F02LogH0_exact q11EdgeS004G025082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F02LogDown = N3.frac (719381212725) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082F02LogUp = N3.frac (1438762425451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F02LogY = N3.frac (169625398837) (1269137026613) := rfl
  have hBridge7 : q11EdgeS004G025082F02LogH0 = N3.frac (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092) (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785) := rfl
  have hBridge8 : q11EdgeS004G025082F02LogP6 = N3.frac (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081) (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (719381212725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719381212724 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1269137026613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269137026612 rfl
  have hInt15 : (0 : Int) * 1269137026613 ≤ (169625398837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169625398837 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G025082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169625398837 : Int) * (37791542730626739931798288129245381861153757465426648563942132623748530014017132381090625496141078180841729675096465345086092 : Int) * (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) = (6410405508348088815908358802557090502038571467054161501026917543291693661620121280693524826824731390844476808511176360609177193601675004 : Int) * 1269137026613 * 37565431841979562113580424874745708948858871978456922340513884966476263544919659099875819765758677471961383868419419277626785 := rfl
  have hBridge21 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0) = N3.frac (6410405508348088815908358802557090502038571467054161501026917543291693661620121280693524826824731390844476808511176360609177193601675004) (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6410405508348088815908358802557090502038571467054161501026917543291693661620121280693524826824731390844476808511176360609177193601675004 : Int) * (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) = (12820811016696177631816717605114181004077142934108323002053835086583387323240242561387049653649462781688953617022352721218354387203350008 : Int) * 1 * 47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) = N3.frac (12820811016696177631816717605114181004077142934108323002053835086583387323240242561387049653649462781688953617022352721218354387203350008) (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22162088806657386972785050272818352296772479327802656073834390641550706180560742519561130516612043850853279103264517969483773013599159799689382510016603682053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169625398837 : Int) * (567401633566992667156103063003256516056560452672169867690649312680464265171060342114711181275143874189955172651901283400732372501448081 : Int) * (22162088806657386972785050272818352296772479327802656073834390641550706180560742519561130516612043850853279103264517969483773013599159799689382510016603682053 : Int) = (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * 1269137026613 * 17462329395433601551377520461548595820293395246009318451663136987921431272595229720656069408418530611439839781691071853818206992574652780826772881 := rfl
  have hBridge31 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) = N3.frac (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797) (22162088806657386972785050272818352296772479327802656073834390641550706180560742519561130516612043850853279103264517969483773013599159799689382510016603682053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1269137026613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169625398837 : Int) * (169625398837 : Int) * (1610708792320086670251769 : Int) = (28772775930611320952569 : Int) * 1269137026613 * 1269137026613 := rfl
  have hBridge36 : (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) = N3.frac (28772775930611320952569) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G025082F02LogY ^ 2) = (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogY) := pow_two q11EdgeS004G025082F02LogY
  have hBridge38 : (q11EdgeS004G025082F02LogY ^ 2) = N3.frac (28772775930611320952569) (1610708792320086670251769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1610708792320086670251769 - (28772775930611320952569 : Int) * 1) * (1610708792320086670251769 : Int) = (1581936016389475349299200 : Int) * 1 * 1610708792320086670251769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2)) = N3.frac (1581936016389475349299200) (1610708792320086670251769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22162088806657386972785050272818352296772479327802656073834390641550706180560742519561130516612043850853279103264517969483773013599159799689382510016603682053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1610708792320086670251769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21766197992359563940627913932564749252202046223060486189636545585509609625094048592493303419644207948610910206306387711640293105744816540016786627908494950400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1581936016389475349299200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * 1610708792320086670251769 * (21766197992359563940627913932564749252202046223060486189636545585509609625094048592493303419644207948610910206306387711640293105744816540016786627908494950400 : Int) = (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * 22162088806657386972785050272818352296772479327802656073834390641550706180560742519561130516612043850853279103264517969483773013599159799689382510016603682053 * (1581936016389475349299200 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))) = N3.frac (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797) (21766197992359563940627913932564749252202046223060486189636545585509609625094048592493303419644207948610910206306387711640293105744816540016786627908494950400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21766197992359563940627913932564749252202046223060486189636545585509609625094048592493303419644207948610910206306387711640293105744816540016786627908494950400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * (10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 : Int) = (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * 1 * 21766197992359563940627913932564749252202046223060486189636545585509609625094048592493303419644207948610910206306387711640293105744816540016786627908494950400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2)))) = N3.frac (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797) (10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G025082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G025082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G025082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G025082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1438762425451 : Int) * 549755813888 - (719381212725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G025082F02LogUp - q11EdgeS004G025082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1438762425450 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (719381212725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1438762425450 : Int) = (1 : Int) * 1099511627776 * (719381212725 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G025082F02LogUp - q11EdgeS004G025082F02LogDown) / q11EdgeS004G025082F02LogDown) = N3.frac (1) (1438762425450) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (51306038124847543574337225698188337523047680382928288875571857451558365544864543110877072346304204450297145486293628177437833749255638987182425622927166668800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12820811016696177631816717605114181004077142934108323002053835086583387323240242561387049653649462781688953617022352721218354387203350008 : Int) * 10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 - (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * 47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205) * (51306038124847543574337225698188337523047680382928288875571857451558365544864543110877072346304204450297145486293628177437833749255638987182425622927166668800 : Int) = (13797076670726304541875430477509106558704990639820660828950221562666749386636088388511340523409696543846777081502209693875820911461434987021754993901672973837 : Int) * 47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 * 10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) = N3.frac (13797076670726304541875430477509106558704990639820660828950221562666749386636088388511340523409696543846777081502209693875820911461434987021754993901672973837) (51306038124847543574337225698188337523047680382928288875571857451558365544864543110877072346304204450297145486293628177437833749255638987182425622927166668800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G025082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (51306038124847543574337225698188337523047680382928288875571857451558365544864543110877072346304204450297145486293628177437833749255638987182425622927166668800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (978585016724539634215111268962637663327172858866277482520520352393309889695444929330388495374759758954947385526535571621662783608544139617584717234176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13797076670726304541875430477509106558704990639820660828950221562666749386636088388511340523409696543846777081502209693875820911461434987021754993901672973837 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 51306038124847543574337225698188337523047680382928288875571857451558365544864543110877072346304204450297145486293628177437833749255638987182425622927166668800) * (978585016724539634215111268962637663327172858866277482520520352393309889695444929330388495374759758954947385526535571621662783608544139617584717234176000000000000000000000 : Int) = (2976372134370476859033659533980156088786191164673385127596165544855560132066445138570760615686154547579270382963514173396536245636116760774852537588275068495369361390407193 : Int) * 51306038124847543574337225698188337523047680382928288875571857451558365544864543110877072346304204450297145486293628177437833749255638987182425622927166668800 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogK : Rat) * L2.lo)) = N3.frac (2976372134370476859033659533980156088786191164673385127596165544855560132066445138570760615686154547579270382963514173396536245636116760774852537588275068495369361390407193) (978585016724539634215111268962637663327172858866277482520520352393309889695444929330388495374759758954947385526535571621662783608544139617584717234176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12820811016696177631816717605114181004077142934108323002053835086583387323240242561387049653649462781688953617022352721218354387203350008 : Int) * 10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 + (96245728394566458125008372600604725565913161234918076217239909798923672517967238561401552128859685894028496460229950163201396383455382099673281797 : Int) * 47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205) * (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 : Int) = (96579536701436349867169399578814298502574846366094894444156143969005079753181581105765221408920378247432178839521348623505923091001337070460340175890147415461 : Int) * 47675680471363253132745206212975992009835454462104043011146844672794806299441503111985985895050862076868338399922525413995430270026629205 * 10883098996179781970313956966282374626101023111530243094818272792754804812547024296246651709822103974305455103153193855820146552872408270008393313954247475200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) = N3.frac (96579536701436349867169399578814298502574846366094894444156143969005079753181581105765221408920378247432178839521348623505923091001337070460340175890147415461) (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1438762425450 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((96579536701436349867169399578814298502574846366094894444156143969005079753181581105765221408920378247432178839521348623505923091001337070460340175890147415461 : Int) * 1438762425450 + (1 : Int) * 359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600) * (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 : Int) = (96579536701685968748314147509317990945863846468513668493382547487276778723175632779943971627807768156801548123637775170127519391907198231546161520176128038309 : Int) * 359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 * 1438762425450 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogUp - q11EdgeS004G025082F02LogDown) / q11EdgeS004G025082F02LogDown)) = N3.frac (96579536701685968748314147509317990945863846468513668493382547487276778723175632779943971627807768156801548123637775170127519391907198231546161520176128038309) (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G025082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6850095117071777439505778882738463643290210012063942377643642466753169227868114505312719467623318312684631698685749001351639485259808977323093020639232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((96579536701685968748314147509317990945863846468513668493382547487276778723175632779943971627807768156801548123637775170127519391907198231546161520176128038309 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600) * (6850095117071777439505778882738463643290210012063942377643642466753169227868114505312719467623318312684631698685749001351639485259808977323093020639232000000000000000000000 : Int) = (20834604940719258060168270226673538762841884034162790973384346779369237183949197735532743098697660758320751647167992940841890901408028486300473346076978044338250277303688529 : Int) * 359142266873932805020360579887318362661333762680498022129003002160908558814051801776139506424129431152080018404055397242064836244789472910276979360490166681600 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogUp - q11EdgeS004G025082F02LogDown) / q11EdgeS004G025082F02LogDown)) + ((q11EdgeS004G025082F02LogK : Rat) * L2.hi)) = N3.frac (20834604940719258060168270226673538762841884034162790973384346779369237183949197735532743098697660758320751647167992940841890901408028486300473346076978044338250277303688529) (6850095117071777439505778882738463643290210012063942377643642466753169227868114505312719467623318312684631698685749001351639485259808977323093020639232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (978585016724539634215111268962637663327172858866277482520520352393309889695444929330388495374759758954947385526535571621662783608544139617584717234176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3344171139348 : Int) * 978585016724539634215111268962637663327172858866277482520520352393309889695444929330388495374759758954947385526535571621662783608544139617584717234176000000000000000000000 ≤ (2976372134370476859033659533980156088786191164673385127596165544855560132066445138570760615686154547579270382963514173396536245636116760774852537588275068495369361390407193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225064689506868535324940651734531578561376731243734547145271176974354855144249414633974408640175108972100171206195101116282002667831801121780609424213660724219406888992768 rfl
  have hInt114 : (2976372134370476859033659533980156088786191164673385127596165544855560132066445138570760615686154547579270382963514173396536245636116760774852537588275068495369361390407193 : Int) * 1099511627776 < ((3344171139348 : Int)+1) * 978585016724539634215111268962637663327172858866277482520520352393309889695444929330388495374759758954947385526535571621662783608544139617584717234176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753520327217671098890170617228106084765796127622542935375249175418955034551195514696414086734584649982847214320340470505380780940712338495804107809962339275780593111007231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogK : Rat) * L2.lo))) = N3.frac (3344171139348) 1099511627776 := root129_rdn_cert (3344171139348 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6850095117071777439505778882738463643290210012063942377643642466753169227868114505312719467623318312684631698685749001351639485259808977323093020639232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3344171139369 : Int)-1) * 6850095117071777439505778882738463643290210012063942377643642466753169227868114505312719467623318312684631698685749001351639485259808977323093020639232000000000000000000000 < (20834604940719258060168270226673538762841884034162790973384346779369237183949197735532743098697660758320751647167992940841890901408028486300473346076978044338250277303688529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3024106257664684288297068938847193789080690202623859939157114278779439415374767811068417289184105240142632877364347420872902134607903495450296208877287137861962809688981503 rfl
  have hInt118 : (20834604940719258060168270226673538762841884034162790973384346779369237183949197735532743098697660758320751647167992940841890901408028486300473346076978044338250277303688529 : Int) * 1099511627776 ≤ (3344171139369 : Int) * 6850095117071777439505778882738463643290210012063942377643642466753169227868114505312719467623318312684631698685749001351639485259808977323093020639232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825988859407093151208709943891269854209519809440082438486528187973729812493346694244302178439213072541998821321401580478737350651905481872796811761944862138037190311018496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogUp - q11EdgeS004G025082F02LogDown) / q11EdgeS004G025082F02LogDown)) + ((q11EdgeS004G025082F02LogK : Rat) * L2.hi))) = N3.frac (3344171139369) 1099511627776 := root129_rup_cert (3344171139369 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G025082F02LogPositive.lo = N3.frac (836042784837) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G025082F02LogPositive.hi = N3.frac (3344171139369) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3344171139348 : Int) * 274877906944 = (836042784837 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogK : Rat) * L2.lo))) = q11EdgeS004G025082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3344171139369 : Int) * 1099511627776 = (3344171139369 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082F02LogY * q11EdgeS004G025082F02LogP6) / ((1 : Rat) - (q11EdgeS004G025082F02LogY ^ 2))))) + ((q11EdgeS004G025082F02LogUp - q11EdgeS004G025082F02LogDown) / q11EdgeS004G025082F02LogDown)) + ((q11EdgeS004G025082F02LogK : Rat) * L2.hi))) = q11EdgeS004G025082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G025082F02LogValue : QI := ⟨((836042784837 : Rat) / 274877906944), ((3344171139369 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F02LogValue_exact : logI q11EdgeS004G025082F02LogArgument = q11EdgeS004G025082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082F02LogArgument q11EdgeS004G025082F02LogK q11EdgeS004G025082F02LogPositive q11EdgeS004G025082F02LogValue q11EdgeS004G025082F02LogK_exact q11EdgeS004G025082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F02LogArgument = N3.frac (741276119816683891812307815459645147806490281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (741276119816683891812307815459645147806490281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741276119816683891812307815459645147806490280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F02LogPositive.lo = N3.frac (836042784837) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G025082F02LogPositive.hi = N3.frac (3344171139369) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082F02LogValue.lo = N3.frac (836042784837) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G025082F02LogValue.hi = N3.frac (3344171139369) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (836042784837 : Int) * 274877906944 = (836042784837 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G025082F02LogPositive.lo = q11EdgeS004G025082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3344171139369 : Int) * 1099511627776 = (3344171139369 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082F02LogPositive.hi = q11EdgeS004G025082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082F02AtanMagnitude : Rat := ((26764902925210620848909 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082F02AtanReduced : Rat := ((4991602069550000000000 : Rat) / 26764902925210620848909)
def q11EdgeS004G025082F02AtanRatio : Rat := ((-6798494647010620848909 : Rat) / 112051213770392483395636)
def q11EdgeS004G025082F02AtanDown : Rat := ((-16677695101 : Rat) / 274877906944)
def q11EdgeS004G025082F02AtanUp : Rat := ((-66710780403 : Rat) / 1099511627776)
def q11EdgeS004G025082F02AtanIndex : Nat := 1
theorem q11EdgeS004G025082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082F02AtanArgument = q11EdgeS004G025082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082F02AtanArgument = N3.frac (26764902925210620848909) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (26764902925210620848909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26764902925210620848909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082F02AtanMagnitude = N3.frac (26764902925210620848909) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26764902925210620848909 : Int) * 4991602069550000000000 = (26764902925210620848909 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082F02AtanArgument = q11EdgeS004G025082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082F02AtanMagnitude = q11EdgeS004G025082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G025082F02AtanMagnitude = N3.frac (26764902925210620848909) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (26764902925210620848909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21773300855660620848908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (26764902925210620848909 : Int) = (4991602069550000000000 : Int) * 1 * (26764902925210620848909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082F02AtanMagnitude) = N3.frac (4991602069550000000000) (26764902925210620848909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082F02AtanReduced = N3.frac (4991602069550000000000) (26764902925210620848909) := rfl
  have hInt14 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 26764902925210620848909 = (4991602069550000000000 : Int) * 26764902925210620848909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082F02AtanMagnitude) = q11EdgeS004G025082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082F02AtanIndex_exact : atIdx q11EdgeS004G025082F02AtanReduced = q11EdgeS004G025082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G025082F02AtanReduced = N3.frac (4991602069550000000000) (26764902925210620848909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26764902925210620848909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26764902925210620848908 rfl
  have hInt12 : (1 : Int) * 26764902925210620848909 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13167913631189379151091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26764902925210620848909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26764902925210620848908 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4991602069550000000000 : Int) * 8 < (3 : Int) * 26764902925210620848909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40361892219231862546726 rfl
  have hBridge25 : q11EdgeS004G025082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G025082F02AtanIndex]
theorem q11EdgeS004G025082F02AtanRatio_exact : (q11EdgeS004G025082F02AtanReduced - (q11EdgeS004G025082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082F02AtanReduced * ((q11EdgeS004G025082F02AtanIndex : Rat) / 4)) = q11EdgeS004G025082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G025082F02AtanReduced = N3.frac (4991602069550000000000) (26764902925210620848909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G025082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G025082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107059611700842483395636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 4 - (1 : Int) * 26764902925210620848909) * (107059611700842483395636 : Int) = (-6798494647010620848909 : Int) * 26764902925210620848909 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082F02AtanReduced - ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6798494647010620848909) (107059611700842483395636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (26764902925210620848909 : Int) = (1247900517387500000000 : Int) * 26764902925210620848909 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082F02AtanReduced * ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247900517387500000000) (26764902925210620848909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26764902925210620848909 + (1247900517387500000000 : Int) * 1) * (26764902925210620848909 : Int) = (28012803442598120848909 : Int) * 1 * 26764902925210620848909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082F02AtanReduced * ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28012803442598120848909) (26764902925210620848909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (107059611700842483395636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26764902925210620848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112051213770392483395636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28012803442598120848909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6798494647010620848909 : Int) * 26764902925210620848909 * (112051213770392483395636 : Int) = (-6798494647010620848909 : Int) * 107059611700842483395636 * (28012803442598120848909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082F02AtanReduced - ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F02AtanReduced * ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6798494647010620848909) (112051213770392483395636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082F02AtanRatio = N3.frac (-6798494647010620848909) (112051213770392483395636) := rfl
  have hInt35 : (112051213770392483395636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (112051213770392483395636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6798494647010620848909 : Int) * 112051213770392483395636 = (-6798494647010620848909 : Int) * 112051213770392483395636 := rfl
  have hBridge38 : ((q11EdgeS004G025082F02AtanReduced - ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F02AtanReduced * ((q11EdgeS004G025082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082F02AtanDown_exact : rdn q11EdgeS004G025082F02AtanRatio = q11EdgeS004G025082F02AtanDown := by
  have hBridge1 : q11EdgeS004G025082F02AtanRatio = N3.frac (-6798494647010620848909) (112051213770392483395636) := rfl
  have hInt2 : 0 < (112051213770392483395636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66710780404 : Int) * 112051213770392483395636 ≤ (-6798494647010620848909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77243574754191904220560 rfl
  have hInt4 : (-6798494647010620848909 : Int) * 1099511627776 < ((-66710780404 : Int)+1) * 112051213770392483395636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34807639016200579175075 rfl
  have hBridge5 : (rdn q11EdgeS004G025082F02AtanRatio) = N3.frac (-66710780404) 1099511627776 := root129_rdn_cert (-66710780404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66710780404 : Int) * 274877906944 = (-16677695101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082F02AtanRatio) = q11EdgeS004G025082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082F02AtanUp_exact : rup q11EdgeS004G025082F02AtanRatio = q11EdgeS004G025082F02AtanUp := by
  have hBridge1 : q11EdgeS004G025082F02AtanRatio = N3.frac (-6798494647010620848909) (112051213770392483395636) := rfl
  have hInt2 : 0 < (112051213770392483395636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66710780403 : Int)-1) * 112051213770392483395636 < (-6798494647010620848909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77243574754191904220559 rfl
  have hInt4 : (-6798494647010620848909 : Int) * 1099511627776 ≤ (-66710780403 : Int) * 112051213770392483395636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34807639016200579175076 rfl
  have hBridge5 : (rup q11EdgeS004G025082F02AtanRatio) = N3.frac (-66710780403) 1099511627776 := root129_rup_cert (-66710780403 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F02AtanUp = N3.frac (-66710780403) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66710780403 : Int) * 1099511627776 = (-66710780403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082F02AtanRatio) = q11EdgeS004G025082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082F02AtanH0 : Rat := ((8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G025082F02AtanH1 : Rat := ((37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G025082F02AtanH2 : Rat := ((298148106960495281293710483526827229352434356471551228529123357188609533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G025082F02AtanH3 : Rat := ((563576722077746784322290444750824407732579840495 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G025082F02AtanH4 : Rat := ((828633191360120283008687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G025082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F02AtanP1 : Rat := ((278145513881919400201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G025082F02AtanP2 : Rat := ((77364926892637017764900724676891598840401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G025082F02AtanP3 : Rat := ((21518707346989649150757078889756401742208019645135357046320601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G025082F02AtanP4 : Rat := ((5985331913103070445285305408163876847129348204398339950896807281362356407869840801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G025082F02AtanP5 : Rat := ((1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G025082F02AtanP6 : Rat := ((463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G025082F02AtanH6_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 6 0 = q11EdgeS004G025082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082F02AtanH5_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 5 1 = q11EdgeS004G025082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-278145513881919400201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH6)) = q11EdgeS004G025082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F02AtanDown ^ 2) 5 0 q11EdgeS004G025082F02AtanH6 q11EdgeS004G025082F02AtanH5 q11EdgeS004G025082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87cfb4b0cb758f4f : q11EdgeS004G025082F02AtanH4 = N3.frac (828633191360120283008687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanH4_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 4 2 = q11EdgeS004G025082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH4 = N3.frac (828633191360120283008687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_87cfb4b0cb758f4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-278145513881919400201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-278145513881919400201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH5) = N3.frac (-278145513881919400201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-278145513881919400201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828633191360120283008687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH5)) = N3.frac (828633191360120283008687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828633191360120283008687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828633191360120283008687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH5)) = q11EdgeS004G025082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F02AtanDown ^ 2) 4 1 q11EdgeS004G025082F02AtanH5 q11EdgeS004G025082F02AtanH4 q11EdgeS004G025082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9e24e1bb4a3c7cf3 : q11EdgeS004G025082F02AtanH3 = N3.frac (563576722077746784322290444750824407732579840495) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanH3_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 3 3 = q11EdgeS004G025082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH3 = N3.frac (563576722077746784322290444750824407732579840495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9e24e1bb4a3c7cf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F02AtanH4 = N3.frac (828633191360120283008687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_87cfb4b0cb758f4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-278145513881919400201 : Int) * (828633191360120283008687 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-230480604830475510970114164453666610712546087 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH4) = N3.frac (-230480604830475510970114164453666610712546087) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-230480604830475510970114164453666610712546087 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563576722077746784322290444750824407732579840495 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH4)) = N3.frac (563576722077746784322290444750824407732579840495) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563576722077746784322290444750824407732579840495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563576722077746784322290444750824407732579840495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH4)) = q11EdgeS004G025082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F02AtanDown ^ 2) 3 2 q11EdgeS004G025082F02AtanH4 q11EdgeS004G025082F02AtanH3 q11EdgeS004G025082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_89b67b368b595268 : q11EdgeS004G025082F02AtanH2 = N3.frac (298148106960495281293710483526827229352434356471551228529123357188609533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanH2_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 2 4 = q11EdgeS004G025082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH2 = N3.frac (298148106960495281293710483526827229352434356471551228529123357188609533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_89b67b368b595268
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F02AtanH3 = N3.frac (563576722077746784322290444750824407732579840495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9e24e1bb4a3c7cf3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-278145513881919400201 : Int) * (563576722077746784322290444750824407732579840495 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-156756336974202549911475951609287111370860177115727828270694650939495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH3) = N3.frac (-156756336974202549911475951609287111370860177115727828270694650939495) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-156756336974202549911475951609287111370860177115727828270694650939495 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298148106960495281293710483526827229352434356471551228529123357188609533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH3)) = N3.frac (298148106960495281293710483526827229352434356471551228529123357188609533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298148106960495281293710483526827229352434356471551228529123357188609533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298148106960495281293710483526827229352434356471551228529123357188609533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH3)) = q11EdgeS004G025082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F02AtanDown ^ 2) 2 3 q11EdgeS004G025082F02AtanH3 q11EdgeS004G025082F02AtanH2 q11EdgeS004G025082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0bcc3a61d96bcf31 : q11EdgeS004G025082F02AtanH1 = N3.frac (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanH1_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 1 5 = q11EdgeS004G025082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH1 = N3.frac (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0bcc3a61d96bcf31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F02AtanH2 = N3.frac (298148106960495281293710483526827229352434356471551228529123357188609533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_89b67b368b595268
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-278145513881919400201 : Int) * (298148106960495281293710483526827229352434356471551228529123357188609533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-82928558423448430411181997794487333916326673082658055663629133809957186945093429972550716133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH2) = N3.frac (-82928558423448430411181997794487333916326673082658055663629133809957186945093429972550716133) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-82928558423448430411181997794487333916326673082658055663629133809957186945093429972550716133 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH2)) = N3.frac (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH2)) = q11EdgeS004G025082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F02AtanDown ^ 2) 1 4 q11EdgeS004G025082F02AtanH2 q11EdgeS004G025082F02AtanH1 q11EdgeS004G025082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_264adaefddc59eb3 : q11EdgeS004G025082F02AtanH0 = N3.frac (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanH0_exact : hsum (-q11EdgeS004G025082F02AtanDown ^ 2) 0 6 = q11EdgeS004G025082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge8 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (-278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F02AtanH0 = N3.frac (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_264adaefddc59eb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F02AtanH1 = N3.frac (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0bcc3a61d96bcf31
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-278145513881919400201 : Int) * (37561496284237854443829694324010821082314809241863843856092246370259009232681368900296632792347 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10447561686153144111945478813906604511116465325623962140748968754851272944481440505818126887697200152217614023061747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH1) = N3.frac (-10447561686153144111945478813906604511116465325623962140748968754851272944481440505818126887697200152217614023061747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10447561686153144111945478813906604511116465325623962140748968754851272944481440505818126887697200152217614023061747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH1)) = N3.frac (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F02AtanDown ^ 2)) * q11EdgeS004G025082F02AtanH1)) = q11EdgeS004G025082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F02AtanDown ^ 2) 0 5 q11EdgeS004G025082F02AtanH1 q11EdgeS004G025082F02AtanH0 q11EdgeS004G025082F02AtanH1_exact hBridge33
theorem q11EdgeS004G025082F02AtanP0_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c04af45dbe8df754 : q11EdgeS004G025082F02AtanP1 = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanP1_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP1 = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c04af45dbe8df754
  have hBridge2 : q11EdgeS004G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge10 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (278145513881919400201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02AtanP0 * (q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278145513881919400201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (278145513881919400201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F02AtanP0 * (q11EdgeS004G025082F02AtanDown ^ 2)) = q11EdgeS004G025082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02AtanDown ^ 2) 0 q11EdgeS004G025082F02AtanP0 q11EdgeS004G025082F02AtanP1 q11EdgeS004G025082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0582a5311613faf3 : q11EdgeS004G025082F02AtanP2 = N3.frac (77364926892637017764900724676891598840401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanP2_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP2 = N3.frac (77364926892637017764900724676891598840401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0582a5311613faf3
  have hBridge2 : q11EdgeS004G025082F02AtanP1 = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c04af45dbe8df754
  have hBridge3 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge10 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278145513881919400201 : Int) * (278145513881919400201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (77364926892637017764900724676891598840401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02AtanP1 * (q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (77364926892637017764900724676891598840401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77364926892637017764900724676891598840401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (77364926892637017764900724676891598840401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F02AtanP1 * (q11EdgeS004G025082F02AtanDown ^ 2)) = q11EdgeS004G025082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02AtanDown ^ 2) 1 q11EdgeS004G025082F02AtanP1 q11EdgeS004G025082F02AtanP2 q11EdgeS004G025082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9cbb404b8c573517 : q11EdgeS004G025082F02AtanP3 = N3.frac (21518707346989649150757078889756401742208019645135357046320601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanP3_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP3 = N3.frac (21518707346989649150757078889756401742208019645135357046320601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9cbb404b8c573517
  have hBridge2 : q11EdgeS004G025082F02AtanP2 = N3.frac (77364926892637017764900724676891598840401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0582a5311613faf3
  have hBridge3 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge10 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77364926892637017764900724676891598840401 : Int) * (278145513881919400201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (21518707346989649150757078889756401742208019645135357046320601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02AtanP2 * (q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (21518707346989649150757078889756401742208019645135357046320601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21518707346989649150757078889756401742208019645135357046320601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (21518707346989649150757078889756401742208019645135357046320601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F02AtanP2 * (q11EdgeS004G025082F02AtanDown ^ 2)) = q11EdgeS004G025082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02AtanDown ^ 2) 2 q11EdgeS004G025082F02AtanP2 q11EdgeS004G025082F02AtanP3 q11EdgeS004G025082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_003f632188dce1dd : q11EdgeS004G025082F02AtanP4 = N3.frac (5985331913103070445285305408163876847129348204398339950896807281362356407869840801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanP4_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP4 = N3.frac (5985331913103070445285305408163876847129348204398339950896807281362356407869840801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_003f632188dce1dd
  have hBridge2 : q11EdgeS004G025082F02AtanP3 = N3.frac (21518707346989649150757078889756401742208019645135357046320601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9cbb404b8c573517
  have hBridge3 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge10 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21518707346989649150757078889756401742208019645135357046320601 : Int) * (278145513881919400201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5985331913103070445285305408163876847129348204398339950896807281362356407869840801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02AtanP3 * (q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (5985331913103070445285305408163876847129348204398339950896807281362356407869840801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5985331913103070445285305408163876847129348204398339950896807281362356407869840801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5985331913103070445285305408163876847129348204398339950896807281362356407869840801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F02AtanP3 * (q11EdgeS004G025082F02AtanDown ^ 2)) = q11EdgeS004G025082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02AtanDown ^ 2) 3 q11EdgeS004G025082F02AtanP3 q11EdgeS004G025082F02AtanP4 q11EdgeS004G025082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e8ea60be3a4dfe46 : q11EdgeS004G025082F02AtanP5 = N3.frac (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanP5_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP5 = N3.frac (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e8ea60be3a4dfe46
  have hBridge2 : q11EdgeS004G025082F02AtanP4 = N3.frac (5985331913103070445285305408163876847129348204398339950896807281362356407869840801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_003f632188dce1dd
  have hBridge3 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge10 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5985331913103070445285305408163876847129348204398339950896807281362356407869840801 : Int) * (278145513881919400201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02AtanP4 * (q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F02AtanP4 * (q11EdgeS004G025082F02AtanDown ^ 2)) = q11EdgeS004G025082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02AtanDown ^ 2) 4 q11EdgeS004G025082F02AtanP4 q11EdgeS004G025082F02AtanP5 q11EdgeS004G025082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1fe913b6d93caf5d : q11EdgeS004G025082F02AtanP6 = N3.frac (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanP6_exact : (q11EdgeS004G025082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G025082F02AtanP6 = N3.frac (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1fe913b6d93caf5d
  have hBridge2 : q11EdgeS004G025082F02AtanP5 = N3.frac (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e8ea60be3a4dfe46
  have hBridge3 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16677695101 : Int) * (-16677695101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (278145513881919400201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F02AtanDown ^ 2) = (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanDown) := pow_two q11EdgeS004G025082F02AtanDown
  have hBridge10 : (q11EdgeS004G025082F02AtanDown ^ 2) = N3.frac (278145513881919400201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1664793220723905281686783443912882447600602891403150859077647590911676031580772916191034828295277401001 : Int) * (278145513881919400201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F02AtanP5 * (q11EdgeS004G025082F02AtanDown ^ 2)) = N3.frac (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F02AtanP5 * (q11EdgeS004G025082F02AtanDown ^ 2)) = q11EdgeS004G025082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F02AtanDown ^ 2) 5 q11EdgeS004G025082F02AtanP5 q11EdgeS004G025082F02AtanP6 q11EdgeS004G025082F02AtanP5_exact hBridge19
def q11EdgeS004G025082F02AtanSeries : QI := ⟨((-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789 : Rat) / (45045 * 2 ^ 494)), ((-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G025082F02AtanShifted : QI := ⟨((40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G025082F02AtanPositive : QI := ⟨((304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G025082F02AtanValue : QI := ⟨((190547629889 : Rat) / 137438953472), ((762190519557 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6d9b8692c4c2cbfb : q11EdgeS004G025082F02AtanSeries.lo = N3.frac (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7de99be769ef27e1 : q11EdgeS004G025082F02AtanSeries.hi = N3.frac (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanSeries_exact : atser q11EdgeS004G025082F02AtanRatio = q11EdgeS004G025082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082F02AtanRatio q11EdgeS004G025082F02AtanDown q11EdgeS004G025082F02AtanUp q11EdgeS004G025082F02AtanH0 q11EdgeS004G025082F02AtanP6 q11EdgeS004G025082F02AtanSeries
    q11EdgeS004G025082F02AtanDown_exact q11EdgeS004G025082F02AtanUp_exact q11EdgeS004G025082F02AtanH0_exact q11EdgeS004G025082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F02AtanDown = N3.frac (-16677695101) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G025082F02AtanUp = N3.frac (-66710780403) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F02AtanH0 = N3.frac (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_264adaefddc59eb3
  have hBridge7 : q11EdgeS004G025082F02AtanP6 = N3.frac (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1fe913b6d93caf5d
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16677695101 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16677695100 rfl
  have hBridge11 : q11EdgeS004G025082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-16677695101 : Int) * (8522549405220526260297234142873444760151464570434549331886803321602112848195383232528583908935817343309967760127758093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-142136480463476834636001032668450383739372200684311352833551362843234084919597299627959507700526311029951484437550654281739202393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanH0) = N3.frac (-142136480463476834636001032668450383739372200684311352833551362843234084919597299627959507700526311029951484437550654281739202393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082F02AtanDown) = N3.frac (16677695101) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16677695101) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16677695101 : Int) * (463054765885386304617697435374599420101191723023557199106796140926619106956716228249804572448239925482401927324712077001201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) = N3.frac (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) / (13 : Rat)) = N3.frac (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-142136480463476834636001032668450383739372200684311352833551362843234084919597299627959507700526311029951484437550654281739202393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanH0) - (((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) / (13 : Rat))) = N3.frac (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-142136480463476834636001032668450383739372200684311352833551362843234084919597299627959507700526311029951484437550654281739202393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7722686200501409100015066195847220848459086123331728807136695575337581080585021258928963522127410581290459685056308642838464688816301 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-139613874677426034151886757602195428211777136975600498965762095011014713849179844321997336569834146137364057328962418748029110720293852840892877803018859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanH0) + (((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) / (13 : Rat))) = N3.frac (-139613874677426034151886757602195428211777136975600498965762095011014713849179844321997336569834146137364057328962418748029110720293852840892877803018859) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66710780403 : Int) * 274877906944 - (-16677695101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G025082F02AtanUp - q11EdgeS004G025082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-139613874677426034151886757602195428211777136975600498965762095011014713849179844321997336569834146137364057328962418748029110720293852840892877803018859 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanH0) + (((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F02AtanUp - q11EdgeS004G025082F02AtanDown)) = N3.frac (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082F02AtanSeries.lo = N3.frac (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d9b8692c4c2cbfb
  have hBridge53 : q11EdgeS004G025082F02AtanSeries.hi = N3.frac (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7de99be769ef27e1
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanH0) - (((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) / (13 : Rat))) = q11EdgeS004G025082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082F02AtanDown * q11EdgeS004G025082F02AtanH0) + (((-q11EdgeS004G025082F02AtanDown) * q11EdgeS004G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F02AtanUp - q11EdgeS004G025082F02AtanDown)) = q11EdgeS004G025082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ca0da6c2f503a964 : q11EdgeS004G025082F02AtanShifted.lo = N3.frac (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1404f02c5462c92 : q11EdgeS004G025082F02AtanShifted.hi = N3.frac (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanShifted_exact : atanS q11EdgeS004G025082F02AtanReduced = q11EdgeS004G025082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082F02AtanReduced q11EdgeS004G025082F02AtanRatio q11EdgeS004G025082F02AtanIndex q11EdgeS004G025082F02AtanSeries q11EdgeS004G025082F02AtanShifted
    q11EdgeS004G025082F02AtanIndex_exact q11EdgeS004G025082F02AtanRatio_exact q11EdgeS004G025082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082F02AtanSeries.lo = N3.frac (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d9b8692c4c2cbfb
  have hBridge9 : q11EdgeS004G025082F02AtanSeries.hi = N3.frac (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7de99be769ef27e1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-139613874677426087670102127076960491316185874196840978787228929699895347306480181411434225024031470515081265671917747090914728160512747711453171299984789 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G025082F02AtanSeries.lo) = N3.frac (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-139613874675330645330389438409568593592492966463603073359863839521390411383765962931080983964635536481082362621078607689740838081252824608549777183529579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G025082F02AtanSeries.hi) = N3.frac (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082F02AtanShifted.lo = N3.frac (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca0da6c2f503a964
  have hBridge21 : q11EdgeS004G025082F02AtanShifted.hi = N3.frac (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1404f02c5462c92
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G025082F02AtanSeries.lo) = q11EdgeS004G025082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G025082F02AtanSeries.hi) = q11EdgeS004G025082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_faaea9825ffaf034 : q11EdgeS004G025082F02AtanPositive.lo = N3.frac (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff139953048d5534 : q11EdgeS004G025082F02AtanPositive.hi = N3.frac (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F02AtanPositive_exact : atanP q11EdgeS004G025082F02AtanMagnitude = q11EdgeS004G025082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082F02AtanMagnitude q11EdgeS004G025082F02AtanReduced q11EdgeS004G025082F02AtanShifted q11EdgeS004G025082F02AtanPositive
    q11EdgeS004G025082F02AtanReduced_exact q11EdgeS004G025082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F02AtanMagnitude = N3.frac (26764902925210620848909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (26764902925210620848909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21773300855660620848908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082F02AtanShifted.lo = N3.frac (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca0da6c2f503a964
  have hBridge24 : q11EdgeS004G025082F02AtanShifted.hi = N3.frac (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d1404f02c5462c92
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40511468775427100734304233188583991670866967306178609664365910149960438291402629006464478672607960003332428331710312677114478168772885810709842102717680726573179780997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F02AtanShifted.hi) = N3.frac (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40511468775227263779775377157615497143250117235948804619573968725721256406371376350936904667601055239119218586614127429227027195909320476951491482901865851417232621691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F02AtanShifted.lo) = N3.frac (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082F02AtanPositive.lo = N3.frac (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_faaea9825ffaf034
  have hBridge46 : q11EdgeS004G025082F02AtanPositive.hi = N3.frac (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff139953048d5534
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F02AtanShifted.hi) = q11EdgeS004G025082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F02AtanShifted.lo) = q11EdgeS004G025082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082F02AtanValue_exact : atanI q11EdgeS004G025082F02AtanArgument = q11EdgeS004G025082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082F02AtanArgument q11EdgeS004G025082F02AtanMagnitude q11EdgeS004G025082F02AtanPositive q11EdgeS004G025082F02AtanValue
    q11EdgeS004G025082F02AtanMagnitude_exact q11EdgeS004G025082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F02AtanArgument = N3.frac (26764902925210620848909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (26764902925210620848909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26764902925210620848909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F02AtanPositive.lo = N3.frac (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_faaea9825ffaf034
  have hBridge10 : q11EdgeS004G025082F02AtanPositive.hi = N3.frac (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff139953048d5534
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1524381039112 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8142709976291984504339688418355004134308674188552522983151667900542081158330603185616348457206888529539597546006856858271843385245989595646752660917645503177601056768 rfl
  have hInt13 : (304619883447440163565877761068767741431476008041041193637442064526419378750124130448271723503305602644467373882164937757913437300929180601964104694811404911703828152443 : Int) * 1099511627776 < ((1524381039112 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211574732912745312468447885356696833744512581024484391845677590296840528177819931749257383437316542471857908879561520217236678590493917922512373867082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G025082F02AtanPositive.lo) = N3.frac (1524381039112) 1099511627776 := root129_rdn_cert (1524381039112 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1524381039114 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8148323458985093713404771176078085107964959790455781543957785871519818198519288017513895122240031802411096513802734303397373814489583206641027309981535917718963748863 rfl
  have hInt17 : (304619883447640000521505204314181422443956795980146257871628112226723745209299529394786210554993260083354952286733740160807875805920587821099997924505919324450570944389 : Int) * 1099511627776 ≤ (1524381039114 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211569119430052203259382802598973752770856295422581133284871472325862791137631246917359836772283399198986409911765642772111148161250324311518099218018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G025082F02AtanPositive.hi) = N3.frac (1524381039114) 1099511627776 := root129_rup_cert (1524381039114 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082F02AtanValue.lo = N3.frac (190547629889) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G025082F02AtanValue.hi = N3.frac (762190519557) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1524381039112 : Int) * 137438953472 = (190547629889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082F02AtanPositive.lo) = q11EdgeS004G025082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1524381039114 : Int) * 549755813888 = (762190519557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082F02AtanPositive.hi) = q11EdgeS004G025082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082F02 : EV := ⟨⟨((1927144283117 : Rat) / 549755813888), ((963572141571 : Rat) / 274877906944)⟩, ⟨((836042784837 : Rat) / 549755813888), ((3344171139369 : Rat) / 2199023255552)⟩, ⟨((190547629889 : Rat) / 137438953472), ((762190519557 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G025082F02AtU_exact : edge q11EdgeS004G025082F02U q11EdgeS004G025082Y = q11EdgeS004G025082F02 := by
  refine q11Edge082_exact q11EdgeS004G025082F02U q11EdgeS004G025082Y q11EdgeS004G025082F02LogArgument q11EdgeS004G025082F02AtanArgument q11EdgeS004G025082F02LogValue q11EdgeS004G025082F02AtanValue q11EdgeS004G025082F02
    q11EdgeS004G025082F02LogArgument_exact q11EdgeS004G025082F02AtanArgument_exact q11EdgeS004G025082F02LogValue_exact q11EdgeS004G025082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F02U = N3.frac (26764902925210620848909) (5950252330075164205000) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (5950252330075164205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950252330075164204999 rfl
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (26764902925210620848909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26764902925210620848909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082F02LogValue.lo = N3.frac (836042784837) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G025082F02LogValue.hi = N3.frac (3344171139369) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (836042784837 : Int) * (549755813888 : Int) = (836042784837 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) = N3.frac (836042784837) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3344171139369 : Int) * (2199023255552 : Int) = (3344171139369 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) = N3.frac (3344171139369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082F02AtanValue.lo = N3.frac (190547629889) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G025082F02AtanValue.hi = N3.frac (762190519557) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((836042784837 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (286286970949 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) - (1 : Rat)) = N3.frac (286286970949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26764902925210620848909 : Int) * (286286970949 : Int) * (3271185812559440317735019479040000 : Int) = (7662442986202578130677864601344641 : Int) * 5950252330075164205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) - (1 : Rat))) = N3.frac (7662442986202578130677864601344641) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1277806958031031374115241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (190547629889 : Int) * (1277806958031031374115241984 : Int) = (1486153037034030994968671875 : Int) * 1190050466015032841 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.lo) = N3.frac (1486153037034030994968671875) (1277806958031031374115241984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1277806958031031374115241984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7662442986202578130677864601344641 : Int) * 1277806958031031374115241984 + (1486153037034030994968671875 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (11466994761009697477797664601344641 : Int) * 3271185812559440317735019479040000 * 1277806958031031374115241984 := rfl
  have hBridge57 : ((q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.lo)) = N3.frac (11466994761009697477797664601344641) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3344171139369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1145147883817 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) - (1 : Rat)) = N3.frac (1145147883817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26764902925210620848909 : Int) * (1145147883817 : Int) * (13084743250237761270940077916160000 : Int) = (30649771945372375484140881443205653 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) - (1 : Rat))) = N3.frac (30649771945372375484140881443205653) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (762190519557 : Int) * (5111227832124125496460967936 : Int) = (5944612148143923358108359375 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.hi) = N3.frac (5944612148143923358108359375) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((30649771945372375484140881443205653 : Int) * 5111227832124125496460967936 + (5944612148143923358108359375 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (45867979044620819280898281443205653 : Int) * 13084743250237761270940077916160000 * 5111227832124125496460967936 := rfl
  have hBridge77 : ((q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.hi)) = N3.frac (45867979044620819280898281443205653) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3854288566234 : Int) * 3271185812559440317735019479040000 ≤ (11466994761009697477797664601344641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1909078990230195194597129548988416 rfl
  have hInt80 : (11466994761009697477797664601344641 : Int) * 1099511627776 < ((3854288566234 : Int)+1) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1362106822329245123137889930051583 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.lo))) = N3.frac (3854288566234) 1099511627776 := root129_rdn_cert (3854288566234 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3854288566284 : Int)-1) * 13084743250237761270940077916160000 < (45867979044620819280898281443205653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6431956399938390019385348721737727 rfl
  have hInt84 : (45867979044620819280898281443205653 : Int) * 1099511627776 ≤ (3854288566284 : Int) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6652786850299371251554729194422272 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.hi))) = N3.frac (3854288566284) 1099511627776 := root129_rup_cert (3854288566284 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082F02.g.lo = N3.frac (1927144283117) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3854288566234 : Int) * 549755813888 = (1927144283117 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.lo))) = q11EdgeS004G025082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082F02.g.hi = N3.frac (963572141571) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3854288566284 : Int) * 274877906944 = (963572141571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F02AtanValue.hi))) = q11EdgeS004G025082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082F02.l.lo = N3.frac (836042784837) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (836042784837 : Int) * 549755813888 = (836042784837 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.lo) = q11EdgeS004G025082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082F02.l.hi = N3.frac (3344171139369) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3344171139369 : Int) * 2199023255552 = (3344171139369 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F02LogValue.hi) = q11EdgeS004G025082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082F02.a.lo = N3.frac (190547629889) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (190547629889 : Int) * 137438953472 = (190547629889 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G025082F02AtanValue.lo = q11EdgeS004G025082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082F02.a.hi = N3.frac (762190519557) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (762190519557 : Int) * 549755813888 = (762190519557 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G025082F02AtanValue.hi = q11EdgeS004G025082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082F02_exact : edge (q11EdgeS004G025082X + frequencyEdge 2) q11EdgeS004G025082Y = q11EdgeS004G025082F02 := by
  rw [q11EdgeS004G025082F02U_exact]
  exact q11EdgeS004G025082F02AtU_exact

end Li2Lean.P0.Q11Data
end
