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
def q11EdgeS004G025082F03U : Rat := ((32715155255285785053909 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082F03LogArgument : Rat := ((1095197474598188962878667132380627770036180281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082F03AtanArgument : Rat := ((32715155255285785053909 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082F03U_exact : q11EdgeS004G025082X + frequencyEdge 3 = q11EdgeS004G025082F03U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 2 + (7 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (32715155255285785053909 : Int) * 5950252330075164205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G025082X + frequencyEdge 3) = N3.frac (32715155255285785053909) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082F03U = N3.frac (32715155255285785053909) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32715155255285785053909 : Int) * 5950252330075164205000 = (32715155255285785053909 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X + frequencyEdge 3) = q11EdgeS004G025082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082F03LogArgument_exact : q11EdgeS004G025082F03U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082F03LogArgument := by
  have hBridge1 : q11EdgeS004G025082F03U = N3.frac (32715155255285785053909) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32715155255285785053909 : Int) * (32715155255285785053909 : Int) * (35405502791564920871873344957713282025000000 : Int) = (1070281383377453119841464632380627770036180281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082F03U * q11EdgeS004G025082F03U) = N3.frac (1070281383377453119841464632380627770036180281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03U ^ 2) = (q11EdgeS004G025082F03U * q11EdgeS004G025082F03U) := pow_two q11EdgeS004G025082F03U
  have hBridge8 : (q11EdgeS004G025082F03U ^ 2) = N3.frac (1070281383377453119841464632380627770036180281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1070281383377453119841464632380627770036180281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (1095197474598188962878667132380627770036180281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082F03U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (1095197474598188962878667132380627770036180281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082F03LogArgument = N3.frac (1095197474598188962878667132380627770036180281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1095197474598188962878667132380627770036180281 : Int) * 35405502791564920871873344957713282025000000 = (1095197474598188962878667132380627770036180281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082F03U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082F03AtanArgument_exact : q11EdgeS004G025082F03U / q11EdgeS004G025082Y = q11EdgeS004G025082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G025082F03U = N3.frac (32715155255285785053909) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32715155255285785053909 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (32715155255285785053909 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082F03U / q11EdgeS004G025082Y) = N3.frac (32715155255285785053909) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082F03AtanArgument = N3.frac (32715155255285785053909) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32715155255285785053909 : Int) * 4991602069550000000000 = (32715155255285785053909 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082F03U / q11EdgeS004G025082Y) = q11EdgeS004G025082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082F03LogK : Int := 5
def q11EdgeS004G025082F03LogDown : Rat := ((132856108943 : Rat) / 137438953472)
def q11EdgeS004G025082F03LogUp : Rat := ((1062848871545 : Rat) / 1099511627776)
def q11EdgeS004G025082F03LogY : Rat := ((-4582844529 : Rat) / 270295062415)
theorem q11EdgeS004G025082F03LogK_exact : logRed q11EdgeS004G025082F03LogArgument = q11EdgeS004G025082F03LogK := by
  have hBridge1 : q11EdgeS004G025082F03LogArgument = N3.frac (1095197474598188962878667132380627770036180281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11966071205162820561840483100338272925506121 : Int) * 1095197474598188962878667132380627770036180281 + (-370146161796031342498361126935581510878234861 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082F03LogArgument.num = (1095197474598188962878667132380627770036180281 : Int) ∧ q11EdgeS004G025082F03LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (11966071205162820561840483100338272925506121) (-370146161796031342498361126935581510878234861) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1095197474598188962878667132380627770036180281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1095197474598188962878667132380627770036180281 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1095197474598188962878667132380627770036180281 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1095197474598188962878667132380627770036180281 : Int) * 1 * (1132976089330077467899947038646825024800000000 : Int) = (1095197474598188962878667132380627770036180281 : Int) * 35405502791564920871873344957713282025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082F03LogArgument / pow2z (5 : Int)) = N3.frac (1095197474598188962878667132380627770036180281) (1132976089330077467899947038646825024800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1095197474598188962878667132380627770036180281 : Int) * 3 ≤ (4 : Int) * 1132976089330077467899947038646825024800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1246311933525742982963786757445416789091459157 rfl
  have hBridge42 : (q11EdgeS004G025082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1132976089330077467899947038646825024800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132976089330077467899947038646825024799999999 rfl
  have hInt45 : (2 : Int) * 1132976089330077467899947038646825024800000000 ≤ (1095197474598188962878667132380627770036180281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019640245134411952836107319848233260508540843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G025082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1095197474598188962878667132380627770036180281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G025082F03LogDown_exact : rdn (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK) = q11EdgeS004G025082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogArgument = N3.frac (1095197474598188962878667132380627770036180281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1132976089330077467899947038646825024800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1095197474598188962878667132380627770036180281 : Int) * 1 * (1132976089330077467899947038646825024800000000 : Int) = (1095197474598188962878667132380627770036180281 : Int) * 35405502791564920871873344957713282025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK) = N3.frac (1095197474598188962878667132380627770036180281) (1132976089330077467899947038646825024800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1132976089330077467899947038646825024800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1062848871544 : Int) * 1132976089330077467899947038646825024800000000 ≤ (1095197474598188962878667132380627770036180281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 812182420800943985951583074129764884503085056 rfl
  have hInt18 : (1095197474598188962878667132380627770036180281 : Int) * 1099511627776 < ((1062848871544 : Int)+1) * 1132976089330077467899947038646825024800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320793668529133481948363964517060140296914943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK)) = N3.frac (1062848871544) 1099511627776 := root129_rdn_cert (1062848871544 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F03LogDown = N3.frac (132856108943) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1062848871544 : Int) * 137438953472 = (132856108943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK)) = q11EdgeS004G025082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F03LogUp_exact : rup (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK) = q11EdgeS004G025082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogArgument = N3.frac (1095197474598188962878667132380627770036180281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1132976089330077467899947038646825024800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1095197474598188962878667132380627770036180281 : Int) * 1 * (1132976089330077467899947038646825024800000000 : Int) = (1095197474598188962878667132380627770036180281 : Int) * 35405502791564920871873344957713282025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK) = N3.frac (1095197474598188962878667132380627770036180281) (1132976089330077467899947038646825024800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1132976089330077467899947038646825024800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1062848871545 : Int)-1) * 1132976089330077467899947038646825024800000000 < (1095197474598188962878667132380627770036180281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812182420800943985951583074129764884503085055 rfl
  have hInt18 : (1095197474598188962878667132380627770036180281 : Int) * 1099511627776 ≤ (1062848871545 : Int) * 1132976089330077467899947038646825024800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320793668529133481948363964517060140296914944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK)) = N3.frac (1062848871545) 1099511627776 := root129_rup_cert (1062848871545 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F03LogUp = N3.frac (1062848871545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1062848871545 : Int) * 1099511627776 = (1062848871545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082F03LogArgument / pow2z q11EdgeS004G025082F03LogK)) = q11EdgeS004G025082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F03LogY_exact : logCoordinate q11EdgeS004G025082F03LogDown = q11EdgeS004G025082F03LogY := by
  have hBridge1 : q11EdgeS004G025082F03LogDown = N3.frac (132856108943) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((132856108943 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-4582844529 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082F03LogDown - (1 : Rat)) = N3.frac (-4582844529) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((132856108943 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (270295062415 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082F03LogDown + (1 : Rat)) = N3.frac (270295062415) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4582844529 : Int) * 137438953472 * (270295062415 : Int) = (-4582844529 : Int) * 137438953472 * (270295062415 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082F03LogDown - (1 : Rat)) / (q11EdgeS004G025082F03LogDown + (1 : Rat))) = N3.frac (-4582844529) (270295062415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082F03LogDown = ((q11EdgeS004G025082F03LogDown - (1 : Rat)) / (q11EdgeS004G025082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082F03LogDown = N3.frac (-4582844529) (270295062415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt23 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4582844529 : Int) * 270295062415 = (-4582844529 : Int) * 270295062415 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082F03LogDown = q11EdgeS004G025082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082F03LogH0 : Rat := ((22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476 : Rat) / 22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875)
def q11EdgeS004G025082F03LogH1 : Rat := ((313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083 : Rat) / 940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625)
def q11EdgeS004G025082F03LogH2 : Rat := ((858105216611609692748112535241684071473882009677391532690326070744096 : Rat) / 4289645065705043942312760232647442225204355744673938192711042785296875)
def q11EdgeS004G025082F03LogH3 : Rat := ((8389657079949776282870702252355364033588561681 : Rat) / 58714468589183224631908897052289897164542956875)
def q11EdgeS004G025082F03LogH4 : Rat := ((803842650601009069041044 : Rat) / 7232882655826945817590275)
def q11EdgeS004G025082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F03LogP1 : Rat := ((21002463976985231841 : Rat) / 73059420765928745632225)
def q11EdgeS004G025082F03LogP2 : Rat := ((441103493104562321074192001412520249281 : Rat) / 5337678962653020421082627004753627014958450625)
def q11EdgeS004G025082F03LogP3 : Rat := ((9264260224050923756190601874064956934033874326904898556321 : Rat) / 389967733245913085664796384786131111382214158606721653882822071390625)
def q11EdgeS004G025082F03LogP4 : Rat := ((194572291629046659134960486939869648522320921588235289066525358628858381016961 : Rat) / 28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625)
def q11EdgeS004G025082F03LogP5 : Rat := ((4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201 : Rat) / 2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625)
def q11EdgeS004G025082F03LogP6 : Rat := ((85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041 : Rat) / 152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625)
theorem q11EdgeS004G025082F03LogH6_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 6 0 = q11EdgeS004G025082F03LogH6 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082F03LogH5_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 5 1 = q11EdgeS004G025082F03LogH5 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21002463976985231841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 73059420765928745632225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH6)) = q11EdgeS004G025082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 5 0 q11EdgeS004G025082F03LogH6 q11EdgeS004G025082F03LogH5 q11EdgeS004G025082F03LogH6_exact hBridge32
theorem q11EdgeS004G025082F03LogH4_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 4 2 = q11EdgeS004G025082F03LogH4 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH4 = N3.frac (803842650601009069041044) (7232882655826945817590275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (803653628425216201954475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21002463976985231841 : Int) * (1 : Int) * (803653628425216201954475 : Int) = (21002463976985231841 : Int) * 73059420765928745632225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH5) = N3.frac (21002463976985231841) (803653628425216201954475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (803653628425216201954475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7232882655826945817590275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 803653628425216201954475 + (21002463976985231841 : Int) * 9) * (7232882655826945817590275 : Int) = (803842650601009069041044 : Int) * 9 * 803653628425216201954475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH5)) = N3.frac (803842650601009069041044) (7232882655826945817590275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7232882655826945817590275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7232882655826945817590275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (803842650601009069041044 : Int) * 7232882655826945817590275 = (803842650601009069041044 : Int) * 7232882655826945817590275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH5)) = q11EdgeS004G025082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 4 1 q11EdgeS004G025082F03LogH5 q11EdgeS004G025082F03LogH4 q11EdgeS004G025082F03LogH5_exact hBridge32
theorem q11EdgeS004G025082F03LogH3_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 3 3 = q11EdgeS004G025082F03LogH3 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH3 = N3.frac (8389657079949776282870702252355364033588561681) (58714468589183224631908897052289897164542956875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F03LogH4 = N3.frac (803842650601009069041044) (7232882655826945817590275) := rfl
  have hInt19 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7232882655826945817590275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58714468589183224631908897052289897164542956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21002463976985231841 : Int) * (803842650601009069041044 : Int) * (58714468589183224631908897052289897164542956875 : Int) = (1875852923601335455145530599664438653853556 : Int) * 73059420765928745632225 * 7232882655826945817590275 := rfl
  have hBridge23 : ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH4) = N3.frac (1875852923601335455145530599664438653853556) (58714468589183224631908897052289897164542956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58714468589183224631908897052289897164542956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58714468589183224631908897052289897164542956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58714468589183224631908897052289897164542956875 + (1875852923601335455145530599664438653853556 : Int) * 7) * (58714468589183224631908897052289897164542956875 : Int) = (8389657079949776282870702252355364033588561681 : Int) * 7 * 58714468589183224631908897052289897164542956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH4)) = N3.frac (8389657079949776282870702252355364033588561681) (58714468589183224631908897052289897164542956875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58714468589183224631908897052289897164542956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58714468589183224631908897052289897164542956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8389657079949776282870702252355364033588561681 : Int) * 58714468589183224631908897052289897164542956875 = (8389657079949776282870702252355364033588561681 : Int) * 58714468589183224631908897052289897164542956875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH4)) = q11EdgeS004G025082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 3 2 q11EdgeS004G025082F03LogH4 q11EdgeS004G025082F03LogH3 q11EdgeS004G025082F03LogH4_exact hBridge32
theorem q11EdgeS004G025082F03LogH2_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 2 4 = q11EdgeS004G025082F03LogH2 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH2 = N3.frac (858105216611609692748112535241684071473882009677391532690326070744096) (4289645065705043942312760232647442225204355744673938192711042785296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F03LogH3 = N3.frac (8389657079949776282870702252355364033588561681) (58714468589183224631908897052289897164542956875) := rfl
  have hInt19 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58714468589183224631908897052289897164542956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21002463976985231841 : Int) * (8389657079949776282870702252355364033588561681 : Int) * (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) = (176203470600904285560488712195626433010860742603894148117513684721 : Int) * 73059420765928745632225 * 58714468589183224631908897052289897164542956875 := rfl
  have hBridge23 : ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH3) = N3.frac (176203470600904285560488712195626433010860742603894148117513684721) (4289645065705043942312760232647442225204355744673938192711042785296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4289645065705043942312760232647442225204355744673938192711042785296875 + (176203470600904285560488712195626433010860742603894148117513684721 : Int) * 5) * (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) = (858105216611609692748112535241684071473882009677391532690326070744096 : Int) * 5 * 4289645065705043942312760232647442225204355744673938192711042785296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH3)) = N3.frac (858105216611609692748112535241684071473882009677391532690326070744096) (4289645065705043942312760232647442225204355744673938192711042785296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (858105216611609692748112535241684071473882009677391532690326070744096 : Int) * 4289645065705043942312760232647442225204355744673938192711042785296875 = (858105216611609692748112535241684071473882009677391532690326070744096 : Int) * 4289645065705043942312760232647442225204355744673938192711042785296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH3)) = q11EdgeS004G025082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 2 3 q11EdgeS004G025082F03LogH3 q11EdgeS004G025082F03LogH2 q11EdgeS004G025082F03LogH3_exact hBridge32
theorem q11EdgeS004G025082F03LogH1_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 1 5 = q11EdgeS004G025082F03LogH1 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH1 = N3.frac (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083) (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F03LogH2 = N3.frac (858105216611609692748112535241684071473882009677391532690326070744096) (4289645065705043942312760232647442225204355744673938192711042785296875) := rfl
  have hInt19 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4289645065705043942312760232647442225204355744673938192711042785296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313398983791834865882811419767123442363187901275854738356790738316191937382978946106191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21002463976985231841 : Int) * (858105216611609692748112535241684071473882009677391532690326070744096 : Int) * (313398983791834865882811419767123442363187901275854738356790738316191937382978946106191796875 : Int) = (18022323900348441937648621962967167427074557910802487402787235940326805392255197941960736 : Int) * 73059420765928745632225 * 4289645065705043942312760232647442225204355744673938192711042785296875 := rfl
  have hBridge23 : ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH2) = N3.frac (18022323900348441937648621962967167427074557910802487402787235940326805392255197941960736) (313398983791834865882811419767123442363187901275854738356790738316191937382978946106191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313398983791834865882811419767123442363187901275854738356790738316191937382978946106191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313398983791834865882811419767123442363187901275854738356790738316191937382978946106191796875 + (18022323900348441937648621962967167427074557910802487402787235940326805392255197941960736 : Int) * 3) * (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 : Int) = (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083 : Int) * 3 * 313398983791834865882811419767123442363187901275854738356790738316191937382978946106191796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH2)) = N3.frac (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083) (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083 : Int) * 940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 = (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083 : Int) * 940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH2)) = q11EdgeS004G025082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 1 4 q11EdgeS004G025082F03LogH2 q11EdgeS004G025082F03LogH1 q11EdgeS004G025082F03LogH2_exact hBridge32
theorem q11EdgeS004G025082F03LogH0_exact : hsum (q11EdgeS004G025082F03LogY ^ 2) 0 6 = q11EdgeS004G025082F03LogH0 := by
  have hBridge1 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt2 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge6 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge8 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F03LogH0 = N3.frac (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476) (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F03LogH1 = N3.frac (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083) (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625) := rfl
  have hInt19 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21002463976985231841 : Int) * (313453050763535911208624365633012343865469124949587145818999100024012917799155711700017679083 : Int) * (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) = (2194428802379095398604097600397626569075969923005416016146309463498646659043139476468435624529236623901163760601 : Int) * 73059420765928745632225 * 940196951375504597648434259301370327089563703827564215070372214948575812148936838318575390625 := rfl
  have hBridge23 : ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH1) = N3.frac (2194428802379095398604097600397626569075969923005416016146309463498646659043139476468435624529236623901163760601) (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 + (2194428802379095398604097600397626569075969923005416016146309463498646659043139476468435624529236623901163760601 : Int) * 1) * (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) = (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476 : Int) * 1 * 22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH1)) = N3.frac (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476) (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476 : Int) * 22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 = (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476 : Int) * 22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F03LogY ^ 2) * q11EdgeS004G025082F03LogH1)) = q11EdgeS004G025082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 0 5 q11EdgeS004G025082F03LogH1 q11EdgeS004G025082F03LogH0 q11EdgeS004G025082F03LogH1_exact hBridge32
theorem q11EdgeS004G025082F03LogP0_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F03LogP0 := by
  have hBridge1 : q11EdgeS004G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082F03LogP1_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F03LogP1 := by
  have hBridge1 : q11EdgeS004G025082F03LogP1 = N3.frac (21002463976985231841) (73059420765928745632225) := rfl
  have hBridge2 : q11EdgeS004G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt4 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge8 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge10 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21002463976985231841 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 1 * 73059420765928745632225 := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogP0 * (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21002463976985231841 : Int) * 73059420765928745632225 = (21002463976985231841 : Int) * 73059420765928745632225 := rfl
  have hBridge19 : (q11EdgeS004G025082F03LogP0 * (q11EdgeS004G025082F03LogY ^ 2)) = q11EdgeS004G025082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 0 q11EdgeS004G025082F03LogP0 q11EdgeS004G025082F03LogP1 q11EdgeS004G025082F03LogP0_exact hBridge19
theorem q11EdgeS004G025082F03LogP2_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F03LogP2 := by
  have hBridge1 : q11EdgeS004G025082F03LogP2 = N3.frac (441103493104562321074192001412520249281) (5337678962653020421082627004753627014958450625) := rfl
  have hBridge2 : q11EdgeS004G025082F03LogP1 = N3.frac (21002463976985231841) (73059420765928745632225) := rfl
  have hBridge3 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt4 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge8 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge10 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge9.trans hBridge8
  have hInt11 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5337678962653020421082627004753627014958450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21002463976985231841 : Int) * (21002463976985231841 : Int) * (5337678962653020421082627004753627014958450625 : Int) = (441103493104562321074192001412520249281 : Int) * 73059420765928745632225 * 73059420765928745632225 := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogP1 * (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (441103493104562321074192001412520249281) (5337678962653020421082627004753627014958450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5337678962653020421082627004753627014958450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5337678962653020421082627004753627014958450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (441103493104562321074192001412520249281 : Int) * 5337678962653020421082627004753627014958450625 = (441103493104562321074192001412520249281 : Int) * 5337678962653020421082627004753627014958450625 := rfl
  have hBridge19 : (q11EdgeS004G025082F03LogP1 * (q11EdgeS004G025082F03LogY ^ 2)) = q11EdgeS004G025082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 1 q11EdgeS004G025082F03LogP1 q11EdgeS004G025082F03LogP2 q11EdgeS004G025082F03LogP1_exact hBridge19
theorem q11EdgeS004G025082F03LogP3_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F03LogP3 := by
  have hBridge1 : q11EdgeS004G025082F03LogP3 = N3.frac (9264260224050923756190601874064956934033874326904898556321) (389967733245913085664796384786131111382214158606721653882822071390625) := rfl
  have hBridge2 : q11EdgeS004G025082F03LogP2 = N3.frac (441103493104562321074192001412520249281) (5337678962653020421082627004753627014958450625) := rfl
  have hBridge3 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt4 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge8 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge10 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge9.trans hBridge8
  have hInt11 : (5337678962653020421082627004753627014958450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (389967733245913085664796384786131111382214158606721653882822071390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (441103493104562321074192001412520249281 : Int) * (21002463976985231841 : Int) * (389967733245913085664796384786131111382214158606721653882822071390625 : Int) = (9264260224050923756190601874064956934033874326904898556321 : Int) * 5337678962653020421082627004753627014958450625 * 73059420765928745632225 := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogP2 * (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (9264260224050923756190601874064956934033874326904898556321) (389967733245913085664796384786131111382214158606721653882822071390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (389967733245913085664796384786131111382214158606721653882822071390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (389967733245913085664796384786131111382214158606721653882822071390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9264260224050923756190601874064956934033874326904898556321 : Int) * 389967733245913085664796384786131111382214158606721653882822071390625 = (9264260224050923756190601874064956934033874326904898556321 : Int) * 389967733245913085664796384786131111382214158606721653882822071390625 := rfl
  have hBridge19 : (q11EdgeS004G025082F03LogP2 * (q11EdgeS004G025082F03LogY ^ 2)) = q11EdgeS004G025082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 2 q11EdgeS004G025082F03LogP2 q11EdgeS004G025082F03LogP3 q11EdgeS004G025082F03LogP2_exact hBridge19
theorem q11EdgeS004G025082F03LogP4_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F03LogP4 := by
  have hBridge1 : q11EdgeS004G025082F03LogP4 = N3.frac (194572291629046659134960486939869648522320921588235289066525358628858381016961) (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625) := rfl
  have hBridge2 : q11EdgeS004G025082F03LogP3 = N3.frac (9264260224050923756190601874064956934033874326904898556321) (389967733245913085664796384786131111382214158606721653882822071390625) := rfl
  have hBridge3 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt4 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge8 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge10 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge9.trans hBridge8
  have hInt11 : (389967733245913085664796384786131111382214158606721653882822071390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9264260224050923756190601874064956934033874326904898556321 : Int) * (21002463976985231841 : Int) * (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 : Int) = (194572291629046659134960486939869648522320921588235289066525358628858381016961 : Int) * 389967733245913085664796384786131111382214158606721653882822071390625 * 73059420765928745632225 := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogP3 * (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (194572291629046659134960486939869648522320921588235289066525358628858381016961) (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194572291629046659134960486939869648522320921588235289066525358628858381016961 : Int) * 28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 = (194572291629046659134960486939869648522320921588235289066525358628858381016961 : Int) * 28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 := rfl
  have hBridge19 : (q11EdgeS004G025082F03LogP3 * (q11EdgeS004G025082F03LogY ^ 2)) = q11EdgeS004G025082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 3 q11EdgeS004G025082F03LogP3 q11EdgeS004G025082F03LogP4 q11EdgeS004G025082F03LogP3_exact hBridge19
theorem q11EdgeS004G025082F03LogP5_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F03LogP5 := by
  have hBridge1 : q11EdgeS004G025082F03LogP5 = N3.frac (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201) (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625) := rfl
  have hBridge2 : q11EdgeS004G025082F03LogP4 = N3.frac (194572291629046659134960486939869648522320921588235289066525358628858381016961) (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625) := rfl
  have hBridge3 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt4 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge8 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge10 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge9.trans hBridge8
  have hInt11 : (28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194572291629046659134960486939869648522320921588235289066525358628858381016961 : Int) * (21002463976985231841 : Int) * (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 : Int) = (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201 : Int) * 28490816708348624171164674524283949305744354661441339850617339846926539762088995100562890625 * 73059420765928745632225 := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogP4 * (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201) (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201 : Int) * 2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 = (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201 : Int) * 2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 := rfl
  have hBridge19 : (q11EdgeS004G025082F03LogP4 * (q11EdgeS004G025082F03LogY ^ 2)) = q11EdgeS004G025082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 4 q11EdgeS004G025082F03LogP4 q11EdgeS004G025082F03LogP5 q11EdgeS004G025082F03LogP4_exact hBridge19
theorem q11EdgeS004G025082F03LogP6_exact : (q11EdgeS004G025082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F03LogP6 := by
  have hBridge1 : q11EdgeS004G025082F03LogP6 = N3.frac (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041) (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625) := rfl
  have hBridge2 : q11EdgeS004G025082F03LogP5 = N3.frac (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201) (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625) := rfl
  have hBridge3 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hInt4 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge8 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge10 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge9.trans hBridge8
  have hInt11 : (2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4086497545858517630794433478192467359235851017681701535200839209881258851869501025954555938255201 : Int) * (21002463976985231841 : Int) * (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 : Int) = (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041 : Int) * 2081522565860195143206371172565494514919948886347015360005879439890919448876644362322520659357936037431889150390625 * 73059420765928745632225 := rfl
  have hBridge15 : (q11EdgeS004G025082F03LogP5 * (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041) (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041 : Int) * 152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 = (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041 : Int) * 152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 := rfl
  have hBridge19 : (q11EdgeS004G025082F03LogP5 * (q11EdgeS004G025082F03LogY ^ 2)) = q11EdgeS004G025082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03LogY ^ 2) 5 q11EdgeS004G025082F03LogP5 q11EdgeS004G025082F03LogP6 q11EdgeS004G025082F03LogP5_exact hBridge19
def q11EdgeS004G025082F03LogPositive : QI := ⟨((3773328978443 : Rat) / 1099511627776), ((3773328978445 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F03LogPositive_exact : logPos q11EdgeS004G025082F03LogArgument q11EdgeS004G025082F03LogK = q11EdgeS004G025082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082F03LogArgument q11EdgeS004G025082F03LogK q11EdgeS004G025082F03LogDown q11EdgeS004G025082F03LogUp q11EdgeS004G025082F03LogY q11EdgeS004G025082F03LogH0 q11EdgeS004G025082F03LogP6 q11EdgeS004G025082F03LogPositive
    q11EdgeS004G025082F03LogDown_exact q11EdgeS004G025082F03LogUp_exact q11EdgeS004G025082F03LogY_exact q11EdgeS004G025082F03LogH0_exact q11EdgeS004G025082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F03LogDown = N3.frac (132856108943) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G025082F03LogUp = N3.frac (1062848871545) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F03LogY = N3.frac (-4582844529) (270295062415) := rfl
  have hBridge7 : q11EdgeS004G025082F03LogH0 = N3.frac (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476) (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875) := rfl
  have hBridge8 : q11EdgeS004G025082F03LogP6 = N3.frac (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041) (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (132856108943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132856108942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (270295062415 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270295062414 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4582844529 : Int) * 1 < (0 : Int) * 270295062415 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4582844528 rfl
  have hBridge16 : q11EdgeS004G025082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082F03LogY) = N3.frac (4582844529) (270295062415) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4582844529) (270295062415))
  have hInt18 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4582844529 : Int) * (22898942653264525670668686995820837290688513719740174376080820148263612584302131125024195688561825648374681818057476 : Int) * (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) = (-104942294058398075459604047970410970041831037743652697440927975078302865781744572909357750203950950550905788312000477294148804 : Int) * 270295062415 * 22896748224462146575270082898220439664119437749817168960064673838800113937643087985547727252937296411750780654296875 := rfl
  have hBridge22 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0) = N3.frac (-104942294058398075459604047970410970041831037743652697440927975078302865781744572909357750203950950550905788312000477294148804) (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-104942294058398075459604047970410970041831037743652697440927975078302865781744572909357750203950950550905788312000477294148804 : Int) * (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) = (-209884588116796150919208095940821940083662075487305394881855950156605731563489145818715500407901901101811576624000954588297608 : Int) * 1 * 6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) = N3.frac (-209884588116796150919208095940821940083662075487305394881855950156605731563489145818715500407901901101811576624000954588297608) (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41105076470175740970196884188869483451536827356918221333486951134362182812302713545561604391002586363463110741187449823202779414855411079788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4582844529 : Int) * (85826517498932072033869126637984235295178409855235221378791787786037891393416613600730536893834335226523830009055041 : Int) * (41105076470175740970196884188869483451536827356918221333486951134362182812302713545561604391002586363463110741187449823202779414855411079788818359375 : Int) = (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * 270295062415 * 152074832972955626123944133864467963894148470758398856612302542324123656198319287916769637121758395119824189634882827140683784121337890625 := rfl
  have hBridge32 : ((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) = N3.frac (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689) (41105076470175740970196884188869483451536827356918221333486951134362182812302713545561604391002586363463110741187449823202779414855411079788818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (270295062415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4582844529 : Int) * (-4582844529 : Int) * (73059420765928745632225 : Int) = (21002463976985231841 : Int) * 270295062415 * 270295062415 := rfl
  have hBridge37 : (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) = N3.frac (21002463976985231841) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082F03LogY ^ 2) = (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogY) := pow_two q11EdgeS004G025082F03LogY
  have hBridge39 : (q11EdgeS004G025082F03LogY ^ 2) = N3.frac (21002463976985231841) (73059420765928745632225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 73059420765928745632225 - (21002463976985231841 : Int) * 1) * (73059420765928745632225 : Int) = (73038418301951760400384 : Int) * 1 * 73059420765928745632225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2)) = N3.frac (73038418301951760400384) (73059420765928745632225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (41105076470175740970196884188869483451536827356918221333486951134362182812302713545561604391002586363463110741187449823202779414855411079788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73059420765928745632225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41093259953171014143442599122965341595992820074609494980749176483010573673578677979738906942883238441176226099684143326437842736773699993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73038418301951760400384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * 73059420765928745632225 * (41093259953171014143442599122965341595992820074609494980749176483010573673578677979738906942883238441176226099684143326437842736773699993600000000000 : Int) = (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * 41105076470175740970196884188869483451536827356918221333486951134362182812302713545561604391002586363463110741187449823202779414855411079788818359375 * (73038418301951760400384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))) = N3.frac (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689) (41093259953171014143442599122965341595992820074609494980749176483010573673578677979738906942883238441176226099684143326437842736773699993600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41093259953171014143442599122965341595992820074609494980749176483010573673578677979738906942883238441176226099684143326437842736773699993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * (20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 : Int) = (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * 1 * 41093259953171014143442599122965341595992820074609494980749176483010573673578677979738906942883238441176226099684143326437842736773699993600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2)))) = N3.frac (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689) (20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G025082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G025082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1062848871545 : Int) * 137438953472 - (132856108943 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G025082F03LogUp - q11EdgeS004G025082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1062848871544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (132856108943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1062848871544 : Int) = (1 : Int) * 1099511627776 * (132856108943 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082F03LogUp - q11EdgeS004G025082F03LogDown) / q11EdgeS004G025082F03LogDown) = N3.frac (1) (1062848871544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45202585948488115557786859035261875755592102082070444478824094131311631040936545777712797637171562285293848709652557659081627010451069992960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-209884588116796150919208095940821940083662075487305394881855950156605731563489145818715500407901901101811576624000954588297608 : Int) * 20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 - (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * 6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125) * (45202585948488115557786859035261875755592102082070444478824094131311631040936545777712797637171562285293848709652557659081627010451069992960000000000 : Int) = (-1532963834200741095441297265104125686803030770288945539489657023297106198092498858514410169005483234390973027954910718377332636376567306740337733663 : Int) * 6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 * 20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) = N3.frac (-1532963834200741095441297265104125686803030770288945539489657023297106198092498858514410169005483234390973027954910718377332636376567306740337733663) (45202585948488115557786859035261875755592102082070444478824094131311631040936545777712797637171562285293848709652557659081627010451069992960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45202585948488115557786859035261875755592102082070444478824094131311631040936545777712797637171562285293848709652557659081627010451069992960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1532963834200741095441297265104125686803030770288945539489657023297106198092498858514410169005483234390973027954910718377332636376567306740337733663 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 45202585948488115557786859035261875755592102082070444478824094131311631040936545777712797637171562285293848709652557659081627010451069992960000000000) * (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 : Int) = (1514914660027978042904323399300814400897202234765151284781833208994124131361286941617568672718731069476285597822435484472536729385281790462968036426470274009 : Int) * 45202585948488115557786859035261875755592102082070444478824094131311631040936545777712797637171562285293848709652557659081627010451069992960000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogK : Rat) * L2.lo)) = N3.frac (1514914660027978042904323399300814400897202234765151284781833208994124131361286941617568672718731069476285597822435484472536729385281790462968036426470274009) (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-209884588116796150919208095940821940083662075487305394881855950156605731563489145818715500407901901101811576624000954588297608 : Int) * 20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 + (393329586163103609663051029714894216310757075683984416303899781285372773159015514257814931407141337025226710045123915106720689 : Int) * 6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125) * (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 : Int) = (-7664819171003705477197833074625040154602566728791000024689448460820483333303808497383772644017917830641193211283596482472108194261843807569340813157 : Int) * 6188877990431536338367505552456717831441905062601538838899281657695094445484349885046959555794083025695532796378148366064453125 * 20546629976585507071721299561482670797996410037304747490374588241505286836789338989869453471441619220588113049842071663218921368386849996800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) = N3.frac (-7664819171003705477197833074625040154602566728791000024689448460820483333303808497383772644017917830641193211283596482472108194261843807569340813157) (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1062848871544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7664819171003705477197833074625040154602566728791000024689448460820483333303808497383772644017917830641193211283596482472108194261843807569340813157 : Int) * 1062848871544 + (1 : Int) * 226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000) * (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 : Int) = (-7664819170791057248655131878622447943587366604458655842546964924881713514442263718319880342929133424910231020038228154362191598411582508369340813157 : Int) * 226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 * 1062848871544 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogUp - q11EdgeS004G025082F03LogDown) / q11EdgeS004G025082F03LogDown)) = N3.frac (-7664819170791057248655131878622447943587366604458655842546964924881713514442263718319880342929133424910231020038228154362191598411582508369340813157) (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7664819170791057248655131878622447943587366604458655842546964924881713514442263718319880342929133424910231020038228154362191598411582508369340813157 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000) * (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 : Int) = (1514914660028393371477919920971928430935039068208252102650565870602826433290956537179160393965062507740909531534673012782413326653275087273142623399945423911 : Int) * 226012929742440577788934295176309378777960510410352222394120470656558155204682728888563988185857811426469243548262788295408135052255349964800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogUp - q11EdgeS004G025082F03LogDown) / q11EdgeS004G025082F03LogDown)) + ((q11EdgeS004G025082F03LogK : Rat) * L2.hi)) = N3.frac (1514914660028393371477919920971928430935039068208252102650565870602826433290956537179160393965062507740909531534673012782413326653275087273142623399945423911) (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3773328978443 : Int) * 441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 ≤ (1514914660027978042904323399300814400897202234765151284781833208994124131361286941617568672718731069476285597822435484472536729385281790462968036426470274009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117395886285559878961541120832414636034632189407607576367438860993380601952878713832722680269165788250782408378056421548900894131457112326793109712335273984 rfl
  have hInt115 : (1514914660027978042904323399300814400897202234765151284781833208994124131361286941617568672718731069476285597822435484472536729385281790462968036426470274009 : Int) * 1099511627776 < ((3773328978443 : Int)+1) * 441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324035617117644374532471174433814619391071932487611607996077683257709544931267241027753859156337749691540332927144336840568119642479118073206890287664726015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogK : Rat) * L2.lo))) = N3.frac (3773328978443) 1099511627776 := root129_rdn_cert (3773328978443 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3773328978445 : Int)-1) * 441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 < (1514914660028393371477919920971928430935039068208252102650565870602826433290956537179160393965062507740909531534673012782413326653275087273142623399945423911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132622978899351382725775711779520989522102999239544251565173078431533340850031052051769295583576242739066790220155262978736161169289483880940513945962151935 rfl
  have hInt119 : (1514914660028393371477919920971928430935039068208252102650565870602826433290956537179160393965062507740909531534673012782413326653275087273142623399945423911 : Int) * 1099511627776 ≤ (3773328978445 : Int) * 441431503403204253494012295266229255425704121895219184363516544251090146884145954860476539425503537942322741305200758389469013773936230400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308808524503852870768236583486708265903601122655674932798343465819556806034114902808707243841927295203255951085045495410732852604646746519059486054037848064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogUp - q11EdgeS004G025082F03LogDown) / q11EdgeS004G025082F03LogDown)) + ((q11EdgeS004G025082F03LogK : Rat) * L2.hi))) = N3.frac (3773328978445) 1099511627776 := root129_rup_cert (3773328978445 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082F03LogPositive.lo = N3.frac (3773328978443) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G025082F03LogPositive.hi = N3.frac (3773328978445) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3773328978443 : Int) * 1099511627776 = (3773328978443 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogK : Rat) * L2.lo))) = q11EdgeS004G025082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3773328978445 : Int) * 1099511627776 = (3773328978445 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082F03LogY * q11EdgeS004G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F03LogY) * q11EdgeS004G025082F03LogP6) / ((1 : Rat) - (q11EdgeS004G025082F03LogY ^ 2))))) + ((q11EdgeS004G025082F03LogUp - q11EdgeS004G025082F03LogDown) / q11EdgeS004G025082F03LogDown)) + ((q11EdgeS004G025082F03LogK : Rat) * L2.hi))) = q11EdgeS004G025082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082F03LogValue : QI := ⟨((3773328978443 : Rat) / 1099511627776), ((3773328978445 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F03LogValue_exact : logI q11EdgeS004G025082F03LogArgument = q11EdgeS004G025082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082F03LogArgument q11EdgeS004G025082F03LogK q11EdgeS004G025082F03LogPositive q11EdgeS004G025082F03LogValue q11EdgeS004G025082F03LogK_exact q11EdgeS004G025082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F03LogArgument = N3.frac (1095197474598188962878667132380627770036180281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (1095197474598188962878667132380627770036180281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1095197474598188962878667132380627770036180280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F03LogPositive.lo = N3.frac (3773328978443) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G025082F03LogPositive.hi = N3.frac (3773328978445) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082F03LogValue.lo = N3.frac (3773328978443) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G025082F03LogValue.hi = N3.frac (3773328978445) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3773328978443 : Int) * 1099511627776 = (3773328978443 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G025082F03LogPositive.lo = q11EdgeS004G025082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3773328978445 : Int) * 1099511627776 = (3773328978445 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082F03LogPositive.hi = q11EdgeS004G025082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082F03AtanMagnitude : Rat := ((32715155255285785053909 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082F03AtanReduced : Rat := ((4991602069550000000000 : Rat) / 32715155255285785053909)
def q11EdgeS004G025082F03AtanRatio : Rat := ((-12748746977085785053909 : Rat) / 135852223090693140215636)
def q11EdgeS004G025082F03AtanDown : Rat := ((-103181201029 : Rat) / 1099511627776)
def q11EdgeS004G025082F03AtanUp : Rat := ((-25795300257 : Rat) / 274877906944)
def q11EdgeS004G025082F03AtanIndex : Nat := 1
theorem q11EdgeS004G025082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082F03AtanArgument = q11EdgeS004G025082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082F03AtanArgument = N3.frac (32715155255285785053909) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (32715155255285785053909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32715155255285785053909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082F03AtanMagnitude = N3.frac (32715155255285785053909) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32715155255285785053909 : Int) * 4991602069550000000000 = (32715155255285785053909 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082F03AtanArgument = q11EdgeS004G025082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082F03AtanMagnitude = q11EdgeS004G025082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G025082F03AtanMagnitude = N3.frac (32715155255285785053909) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (32715155255285785053909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27723553185735785053908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (32715155255285785053909 : Int) = (4991602069550000000000 : Int) * 1 * (32715155255285785053909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082F03AtanMagnitude) = N3.frac (4991602069550000000000) (32715155255285785053909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082F03AtanReduced = N3.frac (4991602069550000000000) (32715155255285785053909) := rfl
  have hInt14 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 32715155255285785053909 = (4991602069550000000000 : Int) * 32715155255285785053909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082F03AtanMagnitude) = q11EdgeS004G025082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082F03AtanIndex_exact : atIdx q11EdgeS004G025082F03AtanReduced = q11EdgeS004G025082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G025082F03AtanReduced = N3.frac (4991602069550000000000) (32715155255285785053909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (32715155255285785053909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32715155255285785053908 rfl
  have hInt12 : (1 : Int) * 32715155255285785053909 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7217661301114214946091 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (32715155255285785053909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32715155255285785053908 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4991602069550000000000 : Int) * 8 < (3 : Int) * 32715155255285785053909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58212649209457355161726 rfl
  have hBridge25 : q11EdgeS004G025082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G025082F03AtanIndex]
theorem q11EdgeS004G025082F03AtanRatio_exact : (q11EdgeS004G025082F03AtanReduced - (q11EdgeS004G025082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082F03AtanReduced * ((q11EdgeS004G025082F03AtanIndex : Rat) / 4)) = q11EdgeS004G025082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G025082F03AtanReduced = N3.frac (4991602069550000000000) (32715155255285785053909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G025082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G025082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130860621021143140215636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 4 - (1 : Int) * 32715155255285785053909) * (130860621021143140215636 : Int) = (-12748746977085785053909 : Int) * 32715155255285785053909 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082F03AtanReduced - ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12748746977085785053909) (130860621021143140215636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (32715155255285785053909 : Int) = (1247900517387500000000 : Int) * 32715155255285785053909 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082F03AtanReduced * ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247900517387500000000) (32715155255285785053909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 32715155255285785053909 + (1247900517387500000000 : Int) * 1) * (32715155255285785053909 : Int) = (33963055772673285053909 : Int) * 1 * 32715155255285785053909 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082F03AtanReduced * ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33963055772673285053909) (32715155255285785053909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130860621021143140215636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32715155255285785053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135852223090693140215636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33963055772673285053909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12748746977085785053909 : Int) * 32715155255285785053909 * (135852223090693140215636 : Int) = (-12748746977085785053909 : Int) * 130860621021143140215636 * (33963055772673285053909 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082F03AtanReduced - ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F03AtanReduced * ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12748746977085785053909) (135852223090693140215636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082F03AtanRatio = N3.frac (-12748746977085785053909) (135852223090693140215636) := rfl
  have hInt35 : (135852223090693140215636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (135852223090693140215636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12748746977085785053909 : Int) * 135852223090693140215636 = (-12748746977085785053909 : Int) * 135852223090693140215636 := rfl
  have hBridge38 : ((q11EdgeS004G025082F03AtanReduced - ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F03AtanReduced * ((q11EdgeS004G025082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082F03AtanDown_exact : rdn q11EdgeS004G025082F03AtanRatio = q11EdgeS004G025082F03AtanDown := by
  have hBridge1 : q11EdgeS004G025082F03AtanRatio = N3.frac (-12748746977085785053909) (135852223090693140215636) := rfl
  have hInt2 : 0 < (135852223090693140215636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103181201029 : Int) * 135852223090693140215636 ≤ (-12748746977085785053909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77413702126486023313060 rfl
  have hInt4 : (-12748746977085785053909 : Int) * 1099511627776 < ((-103181201029 : Int)+1) * 135852223090693140215636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58438520964207116902575 rfl
  have hBridge5 : (rdn q11EdgeS004G025082F03AtanRatio) = N3.frac (-103181201029) 1099511627776 := root129_rdn_cert (-103181201029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103181201029 : Int) * 1099511627776 = (-103181201029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082F03AtanRatio) = q11EdgeS004G025082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082F03AtanUp_exact : rup q11EdgeS004G025082F03AtanRatio = q11EdgeS004G025082F03AtanUp := by
  have hBridge1 : q11EdgeS004G025082F03AtanRatio = N3.frac (-12748746977085785053909) (135852223090693140215636) := rfl
  have hInt2 : 0 < (135852223090693140215636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103181201028 : Int)-1) * 135852223090693140215636 < (-12748746977085785053909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77413702126486023313059 rfl
  have hInt4 : (-12748746977085785053909 : Int) * 1099511627776 ≤ (-103181201028 : Int) * 135852223090693140215636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58438520964207116902576 rfl
  have hBridge5 : (rup q11EdgeS004G025082F03AtanRatio) = N3.frac (-103181201028) 1099511627776 := root129_rup_cert (-103181201028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F03AtanUp = N3.frac (-25795300257) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103181201028 : Int) * 274877906944 = (-25795300257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082F03AtanRatio) = q11EdgeS004G025082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082F03AtanH0 : Rat := ((8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G025082F03AtanH1 : Rat := ((2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G025082F03AtanH2 : Rat := ((1216775352563580635231364793748297633023501760605979764593410362331146925293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G025082F03AtanH3 : Rat := ((143704762026381930400975787216906300070515002886095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G025082F03AtanH4 : Rat := ((13202366773548838725838367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F03AtanP1 : Rat := ((10646360245786910658841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082F03AtanP2 : Rat := ((113344986483071928734922388737087576691463281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082F03AtanP3 : Rat := ((1206711558152631725548669233545355310137486408621459330432069517321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082F03AtanP4 : Rat := ((12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082F03AtanP5 : Rat := ((136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082F03AtanP6 : Rat := ((1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082F03AtanH6_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 6 0 = q11EdgeS004G025082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082F03AtanH5_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 5 1 = q11EdgeS004G025082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10646360245786910658841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH6)) = q11EdgeS004G025082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F03AtanDown ^ 2) 5 0 q11EdgeS004G025082F03AtanH6 q11EdgeS004G025082F03AtanH5 q11EdgeS004G025082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66262a69af58876c : q11EdgeS004G025082F03AtanH4 = N3.frac (13202366773548838725838367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanH4_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 4 2 = q11EdgeS004G025082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH4 = N3.frac (13202366773548838725838367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66262a69af58876c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10646360245786910658841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10646360245786910658841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH5) = N3.frac (-10646360245786910658841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10646360245786910658841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13202366773548838725838367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH5)) = N3.frac (13202366773548838725838367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13202366773548838725838367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13202366773548838725838367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH5)) = q11EdgeS004G025082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F03AtanDown ^ 2) 4 1 q11EdgeS004G025082F03AtanH5 q11EdgeS004G025082F03AtanH4 q11EdgeS004G025082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5a075faa410455a : q11EdgeS004G025082F03AtanH3 = N3.frac (143704762026381930400975787216906300070515002886095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanH3_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 3 3 = q11EdgeS004G025082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH3 = N3.frac (143704762026381930400975787216906300070515002886095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5a075faa410455a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F03AtanH4 = N3.frac (13202366773548838725838367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66262a69af58876c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10646360245786910658841 : Int) * (13202366773548838725838367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-140557152768208357312715888857959839346045552647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH4) = N3.frac (-140557152768208357312715888857959839346045552647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-140557152768208357312715888857959839346045552647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143704762026381930400975787216906300070515002886095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH4)) = N3.frac (143704762026381930400975787216906300070515002886095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143704762026381930400975787216906300070515002886095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143704762026381930400975787216906300070515002886095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH4)) = q11EdgeS004G025082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F03AtanDown ^ 2) 3 2 q11EdgeS004G025082F03AtanH4 q11EdgeS004G025082F03AtanH3 q11EdgeS004G025082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_125e810df04231e3 : q11EdgeS004G025082F03AtanH2 = N3.frac (1216775352563580635231364793748297633023501760605979764593410362331146925293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanH2_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 2 4 = q11EdgeS004G025082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH2 = N3.frac (1216775352563580635231364793748297633023501760605979764593410362331146925293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_125e810df04231e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F03AtanH3 = N3.frac (143704762026381930400975787216906300070515002886095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5a075faa410455a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10646360245786910658841 : Int) * (143704762026381930400975787216906300070515002886095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1529932665567941033972074853308979688988915985764834676972547032927715895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH3) = N3.frac (-1529932665567941033972074853308979688988915985764834676972547032927715895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1529932665567941033972074853308979688988915985764834676972547032927715895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216775352563580635231364793748297633023501760605979764593410362331146925293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH3)) = N3.frac (1216775352563580635231364793748297633023501760605979764593410362331146925293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216775352563580635231364793748297633023501760605979764593410362331146925293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216775352563580635231364793748297633023501760605979764593410362331146925293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH3)) = q11EdgeS004G025082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F03AtanDown ^ 2) 2 3 q11EdgeS004G025082F03AtanH3 q11EdgeS004G025082F03AtanH2 q11EdgeS004G025082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_561d9b426b4d74ad : q11EdgeS004G025082F03AtanH1 = N3.frac (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanH1_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 1 5 = q11EdgeS004G025082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH1 = N3.frac (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_561d9b426b4d74ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F03AtanH2 = N3.frac (1216775352563580635231364793748297633023501760605979764593410362331146925293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_125e810df04231e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10646360245786910658841 : Int) * (1216775352563580635231364793748297633023501760605979764593410362331146925293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12954228741586257204126345813266443022965093263127694684317117666453882783402459532382486036965413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH2) = N3.frac (-12954228741586257204126345813266443022965093263127694684317117666453882783402459532382486036965413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12954228741586257204126345813266443022965093263127694684317117666453882783402459532382486036965413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH2)) = N3.frac (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH2)) = q11EdgeS004G025082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F03AtanDown ^ 2) 1 4 q11EdgeS004G025082F03AtanH2 q11EdgeS004G025082F03AtanH1 q11EdgeS004G025082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6d27ce555fcb2a3 : q11EdgeS004G025082F03AtanH0 = N3.frac (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanH0_exact : hsum (-q11EdgeS004G025082F03AtanDown ^ 2) 0 6 = q11EdgeS004G025082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge8 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (-10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F03AtanH0 = N3.frac (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6d27ce555fcb2a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F03AtanH1 = N3.frac (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_561d9b426b4d74ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10646360245786910658841 : Int) * (2454110797747064887962123724812566249343158630058806254604515939368209900493237375744138724374779867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26127347635890753133359288019076078023581574888293322162254416910743351529168732350558438281160494932897046745945312354147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH1) = N3.frac (-26127347635890753133359288019076078023581574888293322162254416910743351529168732350558438281160494932897046745945312354147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26127347635890753133359288019076078023581574888293322162254416910743351529168732350558438281160494932897046745945312354147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH1)) = N3.frac (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F03AtanDown ^ 2)) * q11EdgeS004G025082F03AtanH1)) = q11EdgeS004G025082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F03AtanDown ^ 2) 0 5 q11EdgeS004G025082F03AtanH1 q11EdgeS004G025082F03AtanH0 q11EdgeS004G025082F03AtanH1_exact hBridge33
theorem q11EdgeS004G025082F03AtanP0_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a19c61449948263 : q11EdgeS004G025082F03AtanP1 = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanP1_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP1 = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a19c61449948263
  have hBridge2 : q11EdgeS004G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge10 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10646360245786910658841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03AtanP0 * (q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10646360245786910658841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10646360245786910658841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F03AtanP0 * (q11EdgeS004G025082F03AtanDown ^ 2)) = q11EdgeS004G025082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03AtanDown ^ 2) 0 q11EdgeS004G025082F03AtanP0 q11EdgeS004G025082F03AtanP1 q11EdgeS004G025082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58d00fedf0a1985b : q11EdgeS004G025082F03AtanP2 = N3.frac (113344986483071928734922388737087576691463281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanP2_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP2 = N3.frac (113344986483071928734922388737087576691463281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58d00fedf0a1985b
  have hBridge2 : q11EdgeS004G025082F03AtanP1 = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a19c61449948263
  have hBridge3 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge10 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10646360245786910658841 : Int) * (10646360245786910658841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (113344986483071928734922388737087576691463281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03AtanP1 * (q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (113344986483071928734922388737087576691463281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113344986483071928734922388737087576691463281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (113344986483071928734922388737087576691463281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F03AtanP1 * (q11EdgeS004G025082F03AtanDown ^ 2)) = q11EdgeS004G025082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03AtanDown ^ 2) 1 q11EdgeS004G025082F03AtanP1 q11EdgeS004G025082F03AtanP2 q11EdgeS004G025082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f5e18d09f62d23e : q11EdgeS004G025082F03AtanP3 = N3.frac (1206711558152631725548669233545355310137486408621459330432069517321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanP3_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP3 = N3.frac (1206711558152631725548669233545355310137486408621459330432069517321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f5e18d09f62d23e
  have hBridge2 : q11EdgeS004G025082F03AtanP2 = N3.frac (113344986483071928734922388737087576691463281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58d00fedf0a1985b
  have hBridge3 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge10 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113344986483071928734922388737087576691463281 : Int) * (10646360245786910658841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1206711558152631725548669233545355310137486408621459330432069517321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03AtanP2 * (q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (1206711558152631725548669233545355310137486408621459330432069517321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1206711558152631725548669233545355310137486408621459330432069517321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1206711558152631725548669233545355310137486408621459330432069517321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F03AtanP2 * (q11EdgeS004G025082F03AtanDown ^ 2)) = q11EdgeS004G025082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03AtanDown ^ 2) 2 q11EdgeS004G025082F03AtanP2 q11EdgeS004G025082F03AtanP3 q11EdgeS004G025082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c03b9d0f37509387 : q11EdgeS004G025082F03AtanP4 = N3.frac (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanP4_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP4 = N3.frac (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c03b9d0f37509387
  have hBridge2 : q11EdgeS004G025082F03AtanP3 = N3.frac (1206711558152631725548669233545355310137486408621459330432069517321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f5e18d09f62d23e
  have hBridge3 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge10 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1206711558152631725548669233545355310137486408621459330432069517321 : Int) * (10646360245786910658841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03AtanP3 * (q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F03AtanP3 * (q11EdgeS004G025082F03AtanDown ^ 2)) = q11EdgeS004G025082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03AtanDown ^ 2) 3 q11EdgeS004G025082F03AtanP3 q11EdgeS004G025082F03AtanP4 q11EdgeS004G025082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4accc3abab1515b0 : q11EdgeS004G025082F03AtanP5 = N3.frac (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanP5_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP5 = N3.frac (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4accc3abab1515b0
  have hBridge2 : q11EdgeS004G025082F03AtanP4 = N3.frac (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c03b9d0f37509387
  have hBridge3 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge10 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12847085960847758232264040056661433177027342830331057185496299086563819848715180971284961 : Int) * (10646360245786910658841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03AtanP4 * (q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F03AtanP4 * (q11EdgeS004G025082F03AtanDown ^ 2)) = q11EdgeS004G025082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03AtanDown ^ 2) 4 q11EdgeS004G025082F03AtanP4 q11EdgeS004G025082F03AtanP5 q11EdgeS004G025082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d37a99523887585b : q11EdgeS004G025082F03AtanP6 = N3.frac (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanP6_exact : (q11EdgeS004G025082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G025082F03AtanP6 = N3.frac (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d37a99523887585b
  have hBridge2 : q11EdgeS004G025082F03AtanP5 = N3.frac (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4accc3abab1515b0
  have hBridge3 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103181201029 : Int) * (-103181201029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10646360245786910658841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F03AtanDown ^ 2) = (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanDown) := pow_two q11EdgeS004G025082F03AtanDown
  have hBridge10 : (q11EdgeS004G025082F03AtanDown ^ 2) = N3.frac (10646360245786910658841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136774705247776708618985023363776606864687813339032229540976779077805805156478338988614791362247839962864990201 : Int) * (10646360245786910658841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F03AtanP5 * (q11EdgeS004G025082F03AtanDown ^ 2)) = N3.frac (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F03AtanP5 * (q11EdgeS004G025082F03AtanDown ^ 2)) = q11EdgeS004G025082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F03AtanDown ^ 2) 5 q11EdgeS004G025082F03AtanP5 q11EdgeS004G025082F03AtanP6 q11EdgeS004G025082F03AtanP5_exact hBridge19
def q11EdgeS004G025082F03AtanSeries : QI := ⟨((-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821 : Rat) / (45045 * 2 ^ 520)), ((-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G025082F03AtanShifted : QI := ⟨((2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082F03AtanPositive : QI := ⟨((20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082F03AtanValue : QI := ⟨((1560631841825 : Rat) / 1099511627776), ((1560631841827 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f1b45a1f6feb9abe : q11EdgeS004G025082F03AtanSeries.lo = N3.frac (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f33d318afa26f37 : q11EdgeS004G025082F03AtanSeries.hi = N3.frac (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanSeries_exact : atser q11EdgeS004G025082F03AtanRatio = q11EdgeS004G025082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082F03AtanRatio q11EdgeS004G025082F03AtanDown q11EdgeS004G025082F03AtanUp q11EdgeS004G025082F03AtanH0 q11EdgeS004G025082F03AtanP6 q11EdgeS004G025082F03AtanSeries
    q11EdgeS004G025082F03AtanDown_exact q11EdgeS004G025082F03AtanUp_exact q11EdgeS004G025082F03AtanH0_exact q11EdgeS004G025082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F03AtanDown = N3.frac (-103181201029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082F03AtanUp = N3.frac (-25795300257) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G025082F03AtanH0 = N3.frac (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6d27ce555fcb2a3
  have hBridge7 : q11EdgeS004G025082F03AtanP6 = N3.frac (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d37a99523887585b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-103181201029 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103181201028 rfl
  have hBridge11 : q11EdgeS004G025082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-103181201029 : Int) * (8921368479935247510024400642971360066528848997264966149795980253502600658759186007041162710834517090992507444139624752193693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-920517514581982926234699375437664758914055982614781543480979165872766219945739401092918019144514904317834195726549609500721746178910097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanH0) = N3.frac (-920517514581982926234699375437664758914055982614781543480979165872766219945739401092918019144514904317834195726549609500721746178910097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082F03AtanDown) = N3.frac (103181201029) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-103181201029) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (103181201029 : Int) * (1456152784579152298697422554920327428361107657990488365891171259091522666078945262948360867210881000286592311618148177658001919017041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) = N3.frac (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) / (13 : Rat)) = N3.frac (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-920517514581982926234699375437664758914055982614781543480979165872766219945739401092918019144514904317834195726549609500721746178910097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanH0) - (((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) / (13 : Rat))) = N3.frac (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-920517514581982926234699375437664758914055982614781543480979165872766219945739401092918019144514904317834195726549609500721746178910097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (150247593194599644494306211483393097464230045264227958250902648420589444118401690360562087885722687026767487918437959403640302416565085497735189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14466886080212865328510846053884176374849851865366013736235169679354139050338451536821203069908891099762476554429914467260522613311463242267671397575852978138051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanH0) + (((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) / (13 : Rat))) = N3.frac (-14466886080212865328510846053884176374849851865366013736235169679354139050338451536821203069908891099762476554429914467260522613311463242267671397575852978138051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25795300257 : Int) * 1099511627776 - (-103181201029 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G025082F03AtanUp - q11EdgeS004G025082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14466886080212865328510846053884176374849851865366013736235169679354139050338451536821203069908891099762476554429914467260522613311463242267671397575852978138051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanH0) + (((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F03AtanUp - q11EdgeS004G025082F03AtanDown)) = N3.frac (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082F03AtanSeries.lo = N3.frac (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1b45a1f6feb9abe
  have hBridge53 : q11EdgeS004G025082F03AtanSeries.hi = N3.frac (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f33d318afa26f37
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanH0) - (((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) / (13 : Rat))) = q11EdgeS004G025082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082F03AtanDown * q11EdgeS004G025082F03AtanH0) + (((-q11EdgeS004G025082F03AtanDown) * q11EdgeS004G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F03AtanUp - q11EdgeS004G025082F03AtanDown)) = q11EdgeS004G025082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8effe4861b4009ec : q11EdgeS004G025082F03AtanShifted.lo = N3.frac (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9576fe67b2114c4e : q11EdgeS004G025082F03AtanShifted.hi = N3.frac (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanShifted_exact : atanS q11EdgeS004G025082F03AtanReduced = q11EdgeS004G025082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082F03AtanReduced q11EdgeS004G025082F03AtanRatio q11EdgeS004G025082F03AtanIndex q11EdgeS004G025082F03AtanSeries q11EdgeS004G025082F03AtanShifted
    q11EdgeS004G025082F03AtanIndex_exact q11EdgeS004G025082F03AtanRatio_exact q11EdgeS004G025082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082F03AtanSeries.lo = N3.frac (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1b45a1f6feb9abe
  have hBridge9 : q11EdgeS004G025082F03AtanSeries.hi = N3.frac (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f33d318afa26f37
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14466886080213906544331684629420521916895431779531440850448850779104817805692006221668943593623089795031524612651009965951797388370130469563418193618352282997821 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G025082F03AtanSeries.lo) = N3.frac (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14466886080072246165061862183821592327633818689123568132898826053863688325092126666846066727550571911349981558589020063148158851983137788203197856764231137160131 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G025082F03AtanSeries.hi) = N3.frac (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082F03AtanShifted.lo = N3.frac (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8effe4861b4009ec
  have hBridge21 : q11EdgeS004G025082F03AtanShifted.hi = N3.frac (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9576fe67b2114c4e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G025082F03AtanSeries.lo) = q11EdgeS004G025082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G025082F03AtanSeries.hi) = q11EdgeS004G025082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c3a58c97fdc39c54 : q11EdgeS004G025082F03AtanPositive.lo = N3.frac (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e3806b3ddca2aa3 : q11EdgeS004G025082F03AtanPositive.hi = N3.frac (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F03AtanPositive_exact : atanP q11EdgeS004G025082F03AtanMagnitude = q11EdgeS004G025082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082F03AtanMagnitude q11EdgeS004G025082F03AtanReduced q11EdgeS004G025082F03AtanShifted q11EdgeS004G025082F03AtanPositive
    q11EdgeS004G025082F03AtanReduced_exact q11EdgeS004G025082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F03AtanMagnitude = N3.frac (32715155255285785053909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (32715155255285785053909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27723553185735785053908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082F03AtanShifted.lo = N3.frac (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8effe4861b4009ec
  have hBridge24 : q11EdgeS004G025082F03AtanShifted.hi = N3.frac (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9576fe67b2114c4e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2232537677118500668999380873458337964482843874417928913070332624615655271029079270190352215235279083556709986628804585859304131531336347521516379955359848644264806633807535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F03AtanShifted.hi) = N3.frac (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2232537677104990882433691094539164446886315552970318623017734964709641336629850872692994879308396787895794253951765904520746807242622707631751356075014658399759172602094690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F03AtanShifted.lo) = N3.frac (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082F03AtanPositive.lo = N3.frac (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3a58c97fdc39c54
  have hBridge46 : q11EdgeS004G025082F03AtanPositive.hi = N3.frac (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e3806b3ddca2aa3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F03AtanShifted.hi) = q11EdgeS004G025082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F03AtanShifted.lo) = q11EdgeS004G025082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082F03AtanValue_exact : atanI q11EdgeS004G025082F03AtanArgument = q11EdgeS004G025082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082F03AtanArgument q11EdgeS004G025082F03AtanMagnitude q11EdgeS004G025082F03AtanPositive q11EdgeS004G025082F03AtanValue
    q11EdgeS004G025082F03AtanMagnitude_exact q11EdgeS004G025082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F03AtanArgument = N3.frac (32715155255285785053909) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (32715155255285785053909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32715155255285785053909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F03AtanPositive.lo = N3.frac (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3a58c97fdc39c54
  have hBridge10 : q11EdgeS004G025082F03AtanPositive.hi = N3.frac (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e3806b3ddca2aa3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1560631841825 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12733293839451465295410927472374423090834045283691354889838919084118064235396636008443028571011734869721270747260391352879357784550570827523669903582407491272957197164899991552 rfl
  have hInt13 : (20928835301341996260973587754407060492446588939513997644817449702056961883155622382418253732464608267929966839369048508550925083928395747885587392023255095499220113098338476627 : Int) * 1099511627776 < ((1560631841825 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2011694153816705758063485516985497290325818812709630454388566883470970450508220524028661559870300406164898321392202986981661347560369925485048448943936700727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G025082F03AtanPositive.lo) = N3.frac (1560631841825) 1099511627776 := root129_rdn_cert (1560631841825 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1560631841827 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12842473344992628563681871177645419462507165041423725923645199194772139427535198087811405506427333654553481760608790160983753721099023221132699821361403840413317128443444330495 rfl
  have hInt17 : (20928835301355506047613002473292574865310489325908407536775846682444980744275988209753556241821014846253241022700497366268913253560372359474657511564154989508769338892683042221 : Int) * 1099511627776 ≤ (1560631841827 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1902514648275542489792541811714500918652699054977259420582286772816895258369658444660284624454701621332687308043804178877265411011917531876018531164940351586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G025082F03AtanPositive.hi) = N3.frac (1560631841827) 1099511627776 := root129_rup_cert (1560631841827 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082F03AtanValue.lo = N3.frac (1560631841825) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G025082F03AtanValue.hi = N3.frac (1560631841827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1560631841825 : Int) * 1099511627776 = (1560631841825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082F03AtanPositive.lo) = q11EdgeS004G025082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1560631841827 : Int) * 1099511627776 = (1560631841827 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082F03AtanPositive.hi) = q11EdgeS004G025082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082F03 : EV := ⟨⟨((2818525950047 : Rat) / 549755813888), ((2818525950051 : Rat) / 549755813888)⟩, ⟨((3773328978443 : Rat) / 2199023255552), ((3773328978445 : Rat) / 2199023255552)⟩, ⟨((1560631841825 : Rat) / 1099511627776), ((1560631841827 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082F03AtU_exact : edge q11EdgeS004G025082F03U q11EdgeS004G025082Y = q11EdgeS004G025082F03 := by
  refine q11Edge082_exact q11EdgeS004G025082F03U q11EdgeS004G025082Y q11EdgeS004G025082F03LogArgument q11EdgeS004G025082F03AtanArgument q11EdgeS004G025082F03LogValue q11EdgeS004G025082F03AtanValue q11EdgeS004G025082F03
    q11EdgeS004G025082F03LogArgument_exact q11EdgeS004G025082F03AtanArgument_exact q11EdgeS004G025082F03LogValue_exact q11EdgeS004G025082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F03U = N3.frac (32715155255285785053909) (5950252330075164205000) := rfl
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
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (32715155255285785053909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32715155255285785053909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082F03LogValue.lo = N3.frac (3773328978443) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G025082F03LogValue.hi = N3.frac (3773328978445) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3773328978443 : Int) * (2199023255552 : Int) = (3773328978443 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) = N3.frac (3773328978443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3773328978445 : Int) * (2199023255552 : Int) = (3773328978445 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) = N3.frac (3773328978445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082F03AtanValue.lo = N3.frac (1560631841825) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082F03AtanValue.hi = N3.frac (1560631841827) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3773328978443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1574305722891 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) - (1 : Rat)) = N3.frac (1574305722891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32715155255285785053909 : Int) * (1574305722891 : Int) * (13084743250237761270940077916160000 : Int) = (51503656143663985488090651650330919 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) - (1 : Rat))) = N3.frac (51503656143663985488090651650330919) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (1560631841825 : Int) * (10222455664248250992921935872 : Int) = (12171958017905153513951171875 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.lo) = N3.frac (12171958017905153513951171875) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((51503656143663985488090651650330919 : Int) * 10222455664248250992921935872 + (12171958017905153513951171875 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (67083762406582581985948151650330919 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.lo)) = N3.frac (67083762406582581985948151650330919) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3773328978445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1574305722893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) - (1 : Rat)) = N3.frac (1574305722893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32715155255285785053909 : Int) * (1574305722893 : Int) * (13084743250237761270940077916160000 : Int) = (51503656143729415798601223220438737 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) - (1 : Rat))) = N3.frac (51503656143729415798601223220438737) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (1560631841827 : Int) * (10222455664248250992921935872 : Int) = (12171958017920752270418515625 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.hi) = N3.frac (12171958017920752270418515625) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51503656143729415798601223220438737 : Int) * 10222455664248250992921935872 + (12171958017920752270418515625 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (67083762406667978704736923220438737 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.hi)) = N3.frac (67083762406667978704736923220438737) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5637051900094 : Int) * 13084743250237761270940077916160000 ≤ (67083762406582581985948151650330919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5136367117296416887713490632966144 rfl
  have hInt80 : (67083762406582581985948151650330919 : Int) * 1099511627776 < ((5637051900094 : Int)+1) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7948376132941344383226587283193855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.lo))) = N3.frac (5637051900094) 1099511627776 := root129_rdn_cert (5637051900094 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5637051900102 : Int)-1) * 13084743250237761270940077916160000 < (67083762406667978704736923220438737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7437849647803640151811218223398911 rfl
  have hInt84 : (67083762406667978704736923220438737 : Int) * 1099511627776 ≤ (5637051900102 : Int) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5646893602434121119128859692761088 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.hi))) = N3.frac (5637051900102) 1099511627776 := root129_rup_cert (5637051900102 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082F03.g.lo = N3.frac (2818525950047) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5637051900094 : Int) * 549755813888 = (2818525950047 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.lo))) = q11EdgeS004G025082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082F03.g.hi = N3.frac (2818525950051) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5637051900102 : Int) * 549755813888 = (2818525950051 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F03AtanValue.hi))) = q11EdgeS004G025082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082F03.l.lo = N3.frac (3773328978443) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3773328978443 : Int) * 2199023255552 = (3773328978443 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.lo) = q11EdgeS004G025082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082F03.l.hi = N3.frac (3773328978445) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3773328978445 : Int) * 2199023255552 = (3773328978445 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F03LogValue.hi) = q11EdgeS004G025082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082F03.a.lo = N3.frac (1560631841825) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1560631841825 : Int) * 1099511627776 = (1560631841825 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082F03AtanValue.lo = q11EdgeS004G025082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082F03.a.hi = N3.frac (1560631841827) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1560631841827 : Int) * 1099511627776 = (1560631841827 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082F03AtanValue.hi = q11EdgeS004G025082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082F03_exact : edge (q11EdgeS004G025082X + frequencyEdge 3) q11EdgeS004G025082Y = q11EdgeS004G025082F03 := by
  rw [q11EdgeS004G025082F03U_exact]
  exact q11EdgeS004G025082F03AtU_exact

end Li2Lean.P0.Q11Data
end
