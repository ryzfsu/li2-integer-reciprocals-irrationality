/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G005.Coordinates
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
def q11EdgeS000G005082F03U : Rat := ((461442157139535025269 : Rat) / 78126390273907405000)
def q11EdgeS000G005082F03LogArgument : Rat := ((212929433974290289981362816242820468522361 : Rat) / 6103732857230893568861166513834025000000)
def q11EdgeS000G005082F03AtanArgument : Rat := ((461442157139535025269 : Rat) / 754711006250000000)
theorem q11EdgeS000G005082F03U_exact : q11EdgeS000G005082X + frequencyEdge 3 = q11EdgeS000G005082F03U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 2 + (7 : Int) * 78126390273907405000) * (78126390273907405000 : Int) = (461442157139535025269 : Int) * 78126390273907405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G005082X + frequencyEdge 3) = N3.frac (461442157139535025269) (78126390273907405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082F03U = N3.frac (461442157139535025269) (78126390273907405000) := rfl
  have hInt9 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461442157139535025269 : Int) * 78126390273907405000 = (461442157139535025269 : Int) * 78126390273907405000 := rfl
  have hBridge12 : (q11EdgeS000G005082X + frequencyEdge 3) = q11EdgeS000G005082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082F03LogArgument_exact : q11EdgeS000G005082F03U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082F03LogArgument := by
  have hBridge1 : q11EdgeS000G005082F03U = N3.frac (461442157139535025269) (78126390273907405000) := rfl
  have hInt2 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461442157139535025269 : Int) * (461442157139535025269 : Int) * (6103732857230893568861166513834025000000 : Int) = (212928864385587335093823753742820468522361 : Int) * 78126390273907405000 * 78126390273907405000 := rfl
  have hBridge6 : (q11EdgeS000G005082F03U * q11EdgeS000G005082F03U) = N3.frac (212928864385587335093823753742820468522361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03U ^ 2) = (q11EdgeS000G005082F03U * q11EdgeS000G005082F03U) := pow_two q11EdgeS000G005082F03U
  have hBridge8 : (q11EdgeS000G005082F03U ^ 2) = N3.frac (212928864385587335093823753742820468522361) (6103732857230893568861166513834025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((212928864385587335093823753742820468522361 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 6103732857230893568861166513834025000000) * (6103732857230893568861166513834025000000 : Int) = (212929433974290289981362816242820468522361 : Int) * 6103732857230893568861166513834025000000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082F03U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (212929433974290289981362816242820468522361) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082F03LogArgument = N3.frac (212929433974290289981362816242820468522361) (6103732857230893568861166513834025000000) := rfl
  have hInt23 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212929433974290289981362816242820468522361 : Int) * 6103732857230893568861166513834025000000 = (212929433974290289981362816242820468522361 : Int) * 6103732857230893568861166513834025000000 := rfl
  have hBridge26 : ((q11EdgeS000G005082F03U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082F03AtanArgument_exact : q11EdgeS000G005082F03U / q11EdgeS000G005082Y = q11EdgeS000G005082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G005082F03U = N3.frac (461442157139535025269) (78126390273907405000) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (461442157139535025269 : Int) * 15625278054781481 * (754711006250000000 : Int) = (461442157139535025269 : Int) * 78126390273907405000 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082F03U / q11EdgeS000G005082Y) = N3.frac (461442157139535025269) (754711006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082F03AtanArgument = N3.frac (461442157139535025269) (754711006250000000) := rfl
  have hInt10 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (461442157139535025269 : Int) * 754711006250000000 = (461442157139535025269 : Int) * 754711006250000000 := rfl
  have hBridge13 : (q11EdgeS000G005082F03U / q11EdgeS000G005082Y) = q11EdgeS000G005082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082F03LogK : Int := 5
def q11EdgeS000G005082F03LogDown : Rat := ((18728804501 : Rat) / 17179869184)
def q11EdgeS000G005082F03LogUp : Rat := ((1198643488065 : Rat) / 1099511627776)
def q11EdgeS000G005082F03LogY : Rat := ((1548935317 : Rat) / 35908673685)
theorem q11EdgeS000G005082F03LogK_exact : logRed q11EdgeS000G005082F03LogArgument = q11EdgeS000G005082F03LogK := by
  have hBridge1 : q11EdgeS000G005082F03LogArgument = N3.frac (212929433974290289981362816242820468522361) (6103732857230893568861166513834025000000) := rfl
  have hInt2 : (6103732857230893568861166513834025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2699925232550572831337209555794113751241 : Int) * 212929433974290289981362816242820468522361 + (-94187207236443823631064903986847653008560 : Int) * 6103732857230893568861166513834025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082F03LogArgument.num = (212929433974290289981362816242820468522361 : Int) ∧ q11EdgeS000G005082F03LogArgument.den = (6103732857230893568861166513834025000000 : Nat) := N3.canonical hInt2 (2699925232550572831337209555794113751241) (-94187207236443823631064903986847653008560) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 212929433974290289981362816242820468522361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212929433974290289981362816242820468522361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212929433974290289981362816242820468522361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6103732857230893568861166513834025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6103732857230893568861166513834025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6103732857230893568861166513834025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195319451431388594203557328442688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212929433974290289981362816242820468522361 : Int) * 1 * (195319451431388594203557328442688800000000 : Int) = (212929433974290289981362816242820468522361 : Int) * 6103732857230893568861166513834025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082F03LogArgument / pow2z (5 : Int)) = N3.frac (212929433974290289981362816242820468522361) (195319451431388594203557328442688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195319451431388594203557328442688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195319451431388594203557328442688799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212929433974290289981362816242820468522361 : Int) * 3 ≤ (4 : Int) * 195319451431388594203557328442688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142489503802683506870140865042293794432917 rfl
  have hBridge42 : (q11EdgeS000G005082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195319451431388594203557328442688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195319451431388594203557328442688799999999 rfl
  have hInt45 : (2 : Int) * 195319451431388594203557328442688800000000 ≤ (212929433974290289981362816242820468522361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248149399060093681536973791843083805567083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G005082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212929433974290289981362816242820468522361 : Int) - (Nat.log2 6103732857230893568861166513834025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G005082F03LogDown_exact : rdn (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK) = q11EdgeS000G005082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogArgument = N3.frac (212929433974290289981362816242820468522361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195319451431388594203557328442688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212929433974290289981362816242820468522361 : Int) * 1 * (195319451431388594203557328442688800000000 : Int) = (212929433974290289981362816242820468522361 : Int) * 6103732857230893568861166513834025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK) = N3.frac (212929433974290289981362816242820468522361) (195319451431388594203557328442688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195319451431388594203557328442688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198643488064 : Int) * 195319451431388594203557328442688800000000 ≤ (212929433974290289981362816242820468522361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27571540581886588449325467485629364699136 rfl
  have hInt18 : (212929433974290289981362816242820468522361 : Int) * 1099511627776 < ((1198643488064 : Int)+1) * 195319451431388594203557328442688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167747910849502005754231860957059435300863 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK)) = N3.frac (1198643488064) 1099511627776 := root129_rdn_cert (1198643488064 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F03LogDown = N3.frac (18728804501) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198643488064 : Int) * 17179869184 = (18728804501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK)) = q11EdgeS000G005082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F03LogUp_exact : rup (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK) = q11EdgeS000G005082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogArgument = N3.frac (212929433974290289981362816242820468522361) (6103732857230893568861166513834025000000) := rfl
  have hInt10 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195319451431388594203557328442688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212929433974290289981362816242820468522361 : Int) * 1 * (195319451431388594203557328442688800000000 : Int) = (212929433974290289981362816242820468522361 : Int) * 6103732857230893568861166513834025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK) = N3.frac (212929433974290289981362816242820468522361) (195319451431388594203557328442688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195319451431388594203557328442688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198643488065 : Int)-1) * 195319451431388594203557328442688800000000 < (212929433974290289981362816242820468522361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27571540581886588449325467485629364699135 rfl
  have hInt18 : (212929433974290289981362816242820468522361 : Int) * 1099511627776 ≤ (1198643488065 : Int) * 195319451431388594203557328442688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167747910849502005754231860957059435300864 rfl
  have hBridge19 : (rup (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK)) = N3.frac (1198643488065) 1099511627776 := root129_rup_cert (1198643488065 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082F03LogUp = N3.frac (1198643488065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198643488065 : Int) * 1099511627776 = (1198643488065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082F03LogArgument / pow2z q11EdgeS000G005082F03LogK)) = q11EdgeS000G005082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082F03LogY_exact : logCoordinate q11EdgeS000G005082F03LogDown = q11EdgeS000G005082F03LogY := by
  have hBridge1 : q11EdgeS000G005082F03LogDown = N3.frac (18728804501) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((18728804501 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (1548935317 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082F03LogDown - (1 : Rat)) = N3.frac (1548935317) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((18728804501 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35908673685 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082F03LogDown + (1 : Rat)) = N3.frac (35908673685) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1548935317 : Int) * 17179869184 * (35908673685 : Int) = (1548935317 : Int) * 17179869184 * (35908673685 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082F03LogDown - (1 : Rat)) / (q11EdgeS000G005082F03LogDown + (1 : Rat))) = N3.frac (1548935317) (35908673685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082F03LogDown = ((q11EdgeS000G005082F03LogDown - (1 : Rat)) / (q11EdgeS000G005082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082F03LogDown = N3.frac (1548935317) (35908673685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt23 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1548935317 : Int) * 35908673685 = (1548935317 : Int) * 35908673685 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082F03LogDown = q11EdgeS000G005082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082F03LogH0 : Rat := ((10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484 : Rat) / 10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375)
def q11EdgeS000G005082F03LogH1 : Rat := ((2630787933915201429615854041286806060555179296312128406430691578445676680374288059581 : Rat) / 7883550906427224814152623760488297131871598164293629159448885246086952460926121484375)
def q11EdgeS000G005082F03LogH2 : Rat := ((1224421064623129061861472447230179992257414947980378330244825504 : Rat) / 6113967805310077776845045698801429978092174132822708759799359375)
def q11EdgeS000G005082F03LogH3 : Rat := ((678352427091904628263472642587831946224261 : Rat) / 4741594589551370145886027659672842989194375)
def q11EdgeS000G005082F03LogH4 : Rat := ((175374742092841670196 : Rat) / 1575973478219325141275)
def q11EdgeS000G005082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F03LogP1 : Rat := ((2399200616249890489 : Rat) / 1289432845815811479225)
def q11EdgeS000G005082F03LogP2 : Rat := ((5756163597013854286345127704492659121 : Rat) / 1662637063868662258947048659885282606600625)
def q11EdgeS000G005082F03LogP3 : Rat := ((13810191249190825500355261764606983715424336620657000169 : Rat) / 2143858840823014285387223816462839083227125994626144630059515625)
def q11EdgeS000G005082F03LogP4 : Rat := ((33133419355587473486444668483083768364028679175134057450813489377504492641 : Rat) / 2764362006149806103663907032898493799487443512154908926040518203173346966818250390625)
def q11EdgeS000G005082F03LogP5 : Rat := ((79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449 : Rat) / 3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625)
def q11EdgeS000G005082F03LogP6 : Rat := ((190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561 : Rat) / 4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625)
theorem q11EdgeS000G005082F03LogH6_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 6 0 = q11EdgeS000G005082F03LogH6 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082F03LogH5_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 5 1 = q11EdgeS000G005082F03LogH5 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399200616249890489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1289432845815811479225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH6)) = q11EdgeS000G005082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 5 0 q11EdgeS000G005082F03LogH6 q11EdgeS000G005082F03LogH5 q11EdgeS000G005082F03LogH6_exact hBridge32
theorem q11EdgeS000G005082F03LogH4_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 4 2 = q11EdgeS000G005082F03LogH4 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH4 = N3.frac (175374742092841670196) (1575973478219325141275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14183761303973926271475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399200616249890489 : Int) * (1 : Int) * (14183761303973926271475 : Int) = (2399200616249890489 : Int) * 1289432845815811479225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH5) = N3.frac (2399200616249890489) (14183761303973926271475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14183761303973926271475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1575973478219325141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14183761303973926271475 + (2399200616249890489 : Int) * 9) * (1575973478219325141275 : Int) = (175374742092841670196 : Int) * 9 * 14183761303973926271475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH5)) = N3.frac (175374742092841670196) (1575973478219325141275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575973478219325141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1575973478219325141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175374742092841670196 : Int) * 1575973478219325141275 = (175374742092841670196 : Int) * 1575973478219325141275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH5)) = q11EdgeS000G005082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 4 1 q11EdgeS000G005082F03LogH5 q11EdgeS000G005082F03LogH4 q11EdgeS000G005082F03LogH5_exact hBridge32
theorem q11EdgeS000G005082F03LogH3_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 3 3 = q11EdgeS000G005082F03LogH3 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH3 = N3.frac (678352427091904628263472642587831946224261) (4741594589551370145886027659672842989194375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F03LogH4 = N3.frac (175374742092841670196) (1575973478219325141275) := rfl
  have hInt19 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1575973478219325141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (677370655650195735126575379953263284170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399200616249890489 : Int) * (175374742092841670196 : Int) * (677370655650195735126575379953263284170625 : Int) = (140253063101270448128180376366951721948 : Int) * 1289432845815811479225 * 1575973478219325141275 := rfl
  have hBridge23 : ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH4) = N3.frac (140253063101270448128180376366951721948) (677370655650195735126575379953263284170625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677370655650195735126575379953263284170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4741594589551370145886027659672842989194375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 677370655650195735126575379953263284170625 + (140253063101270448128180376366951721948 : Int) * 7) * (4741594589551370145886027659672842989194375 : Int) = (678352427091904628263472642587831946224261 : Int) * 7 * 677370655650195735126575379953263284170625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH4)) = N3.frac (678352427091904628263472642587831946224261) (4741594589551370145886027659672842989194375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4741594589551370145886027659672842989194375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4741594589551370145886027659672842989194375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (678352427091904628263472642587831946224261 : Int) * 4741594589551370145886027659672842989194375 = (678352427091904628263472642587831946224261 : Int) * 4741594589551370145886027659672842989194375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH4)) = q11EdgeS000G005082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 3 2 q11EdgeS000G005082F03LogH4 q11EdgeS000G005082F03LogH3 q11EdgeS000G005082F03LogH4_exact hBridge32
theorem q11EdgeS000G005082F03LogH2_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 2 4 = q11EdgeS000G005082F03LogH2 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH2 = N3.frac (1224421064623129061861472447230179992257414947980378330244825504) (6113967805310077776845045698801429978092174132822708759799359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F03LogH3 = N3.frac (678352427091904628263472642587831946224261) (4741594589551370145886027659672842989194375) := rfl
  have hInt19 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4741594589551370145886027659672842989194375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6113967805310077776845045698801429978092174132822708759799359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399200616249890489 : Int) * (678352427091904628263472642587831946224261 : Int) * (6113967805310077776845045698801429978092174132822708759799359375 : Int) = (1627503561113506492463307469893996638980121415836578284953629 : Int) * 1289432845815811479225 * 4741594589551370145886027659672842989194375 := rfl
  have hBridge23 : ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH3) = N3.frac (1627503561113506492463307469893996638980121415836578284953629) (6113967805310077776845045698801429978092174132822708759799359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6113967805310077776845045698801429978092174132822708759799359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6113967805310077776845045698801429978092174132822708759799359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6113967805310077776845045698801429978092174132822708759799359375 + (1627503561113506492463307469893996638980121415836578284953629 : Int) * 5) * (6113967805310077776845045698801429978092174132822708759799359375 : Int) = (1224421064623129061861472447230179992257414947980378330244825504 : Int) * 5 * 6113967805310077776845045698801429978092174132822708759799359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH3)) = N3.frac (1224421064623129061861472447230179992257414947980378330244825504) (6113967805310077776845045698801429978092174132822708759799359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6113967805310077776845045698801429978092174132822708759799359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6113967805310077776845045698801429978092174132822708759799359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1224421064623129061861472447230179992257414947980378330244825504 : Int) * 6113967805310077776845045698801429978092174132822708759799359375 = (1224421064623129061861472447230179992257414947980378330244825504 : Int) * 6113967805310077776845045698801429978092174132822708759799359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH3)) = q11EdgeS000G005082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 2 3 q11EdgeS000G005082F03LogH3 q11EdgeS000G005082F03LogH2 q11EdgeS000G005082F03LogH3_exact hBridge32
theorem q11EdgeS000G005082F03LogH1_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 1 5 = q11EdgeS000G005082F03LogH1 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH1 = N3.frac (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581) (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F03LogH2 = N3.frac (1224421064623129061861472447230179992257414947980378330244825504) (6113967805310077776845045698801429978092174132822708759799359375) := rfl
  have hInt19 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6113967805310077776845045698801429978092174132822708759799359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399200616249890489 : Int) * (1224421064623129061861472447230179992257414947980378330244825504 : Int) * (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) = (2937631772793158231646121124040349931313241547585353281063163083359193398914231456 : Int) * 1289432845815811479225 * 6113967805310077776845045698801429978092174132822708759799359375 := rfl
  have hBridge23 : ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH2) = N3.frac (2937631772793158231646121124040349931313241547585353281063163083359193398914231456) (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 + (2937631772793158231646121124040349931313241547585353281063163083359193398914231456 : Int) * 3) * (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) = (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581 : Int) * 3 * 7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH2)) = N3.frac (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581) (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581 : Int) * 7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 = (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581 : Int) * 7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH2)) = q11EdgeS000G005082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 1 4 q11EdgeS000G005082F03LogH2 q11EdgeS000G005082F03LogH1 q11EdgeS000G005082F03LogH2_exact hBridge32
theorem q11EdgeS000G005082F03LogH0_exact : hsum (q11EdgeS000G005082F03LogY ^ 2) 0 6 = q11EdgeS000G005082F03LogH0 := by
  have hBridge1 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt2 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge6 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge8 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082F03LogH0 = N3.frac (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484) (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082F03LogH1 = N3.frac (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581) (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375) := rfl
  have hInt19 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399200616249890489 : Int) * (2630787933915201429615854041286806060555179296312128406430691578445676680374288059581 : Int) * (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) = (6311788032272127444959807029001599381686305625422802366817727260426636077236799028702807448131557225109 : Int) * 1289432845815811479225 * 7883550906427224814152623760488297131871598164293629159448885246086952460926121484375 := rfl
  have hBridge23 : ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH1) = N3.frac (6311788032272127444959807029001599381686305625422802366817727260426636077236799028702807448131557225109) (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 + (6311788032272127444959807029001599381686305625422802366817727260426636077236799028702807448131557225109 : Int) * 1) * (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) = (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484 : Int) * 1 * 10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH1)) = N3.frac (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484) (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484 : Int) * 10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 = (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484 : Int) * 10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082F03LogY ^ 2) * q11EdgeS000G005082F03LogH1)) = q11EdgeS000G005082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 0 5 q11EdgeS000G005082F03LogH1 q11EdgeS000G005082F03LogH0 q11EdgeS000G005082F03LogH1_exact hBridge32
theorem q11EdgeS000G005082F03LogP0_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F03LogP0 := by
  have hBridge1 : q11EdgeS000G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082F03LogP1_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F03LogP1 := by
  have hBridge1 : q11EdgeS000G005082F03LogP1 = N3.frac (2399200616249890489) (1289432845815811479225) := rfl
  have hBridge2 : q11EdgeS000G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt4 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge8 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge10 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2399200616249890489 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 1 * 1289432845815811479225 := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogP0 * (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2399200616249890489 : Int) * 1289432845815811479225 = (2399200616249890489 : Int) * 1289432845815811479225 := rfl
  have hBridge19 : (q11EdgeS000G005082F03LogP0 * (q11EdgeS000G005082F03LogY ^ 2)) = q11EdgeS000G005082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 0 q11EdgeS000G005082F03LogP0 q11EdgeS000G005082F03LogP1 q11EdgeS000G005082F03LogP0_exact hBridge19
theorem q11EdgeS000G005082F03LogP2_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F03LogP2 := by
  have hBridge1 : q11EdgeS000G005082F03LogP2 = N3.frac (5756163597013854286345127704492659121) (1662637063868662258947048659885282606600625) := rfl
  have hBridge2 : q11EdgeS000G005082F03LogP1 = N3.frac (2399200616249890489) (1289432845815811479225) := rfl
  have hBridge3 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt4 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge8 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge10 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge9.trans hBridge8
  have hInt11 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1662637063868662258947048659885282606600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2399200616249890489 : Int) * (2399200616249890489 : Int) * (1662637063868662258947048659885282606600625 : Int) = (5756163597013854286345127704492659121 : Int) * 1289432845815811479225 * 1289432845815811479225 := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogP1 * (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (5756163597013854286345127704492659121) (1662637063868662258947048659885282606600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1662637063868662258947048659885282606600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1662637063868662258947048659885282606600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5756163597013854286345127704492659121 : Int) * 1662637063868662258947048659885282606600625 = (5756163597013854286345127704492659121 : Int) * 1662637063868662258947048659885282606600625 := rfl
  have hBridge19 : (q11EdgeS000G005082F03LogP1 * (q11EdgeS000G005082F03LogY ^ 2)) = q11EdgeS000G005082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 1 q11EdgeS000G005082F03LogP1 q11EdgeS000G005082F03LogP2 q11EdgeS000G005082F03LogP1_exact hBridge19
theorem q11EdgeS000G005082F03LogP3_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F03LogP3 := by
  have hBridge1 : q11EdgeS000G005082F03LogP3 = N3.frac (13810191249190825500355261764606983715424336620657000169) (2143858840823014285387223816462839083227125994626144630059515625) := rfl
  have hBridge2 : q11EdgeS000G005082F03LogP2 = N3.frac (5756163597013854286345127704492659121) (1662637063868662258947048659885282606600625) := rfl
  have hBridge3 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt4 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge8 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge10 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge9.trans hBridge8
  have hInt11 : (1662637063868662258947048659885282606600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2143858840823014285387223816462839083227125994626144630059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5756163597013854286345127704492659121 : Int) * (2399200616249890489 : Int) * (2143858840823014285387223816462839083227125994626144630059515625 : Int) = (13810191249190825500355261764606983715424336620657000169 : Int) * 1662637063868662258947048659885282606600625 * 1289432845815811479225 := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogP2 * (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (13810191249190825500355261764606983715424336620657000169) (2143858840823014285387223816462839083227125994626144630059515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2143858840823014285387223816462839083227125994626144630059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143858840823014285387223816462839083227125994626144630059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13810191249190825500355261764606983715424336620657000169 : Int) * 2143858840823014285387223816462839083227125994626144630059515625 = (13810191249190825500355261764606983715424336620657000169 : Int) * 2143858840823014285387223816462839083227125994626144630059515625 := rfl
  have hBridge19 : (q11EdgeS000G005082F03LogP2 * (q11EdgeS000G005082F03LogY ^ 2)) = q11EdgeS000G005082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 2 q11EdgeS000G005082F03LogP2 q11EdgeS000G005082F03LogP3 q11EdgeS000G005082F03LogP2_exact hBridge19
theorem q11EdgeS000G005082F03LogP4_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F03LogP4 := by
  have hBridge1 : q11EdgeS000G005082F03LogP4 = N3.frac (33133419355587473486444668483083768364028679175134057450813489377504492641) (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625) := rfl
  have hBridge2 : q11EdgeS000G005082F03LogP3 = N3.frac (13810191249190825500355261764606983715424336620657000169) (2143858840823014285387223816462839083227125994626144630059515625) := rfl
  have hBridge3 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt4 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge8 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge10 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge9.trans hBridge8
  have hInt11 : (2143858840823014285387223816462839083227125994626144630059515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13810191249190825500355261764606983715424336620657000169 : Int) * (2399200616249890489 : Int) * (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 : Int) = (33133419355587473486444668483083768364028679175134057450813489377504492641 : Int) * 2143858840823014285387223816462839083227125994626144630059515625 * 1289432845815811479225 := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogP3 * (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (33133419355587473486444668483083768364028679175134057450813489377504492641) (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33133419355587473486444668483083768364028679175134057450813489377504492641 : Int) * 2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 = (33133419355587473486444668483083768364028679175134057450813489377504492641 : Int) * 2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 := rfl
  have hBridge19 : (q11EdgeS000G005082F03LogP3 * (q11EdgeS000G005082F03LogY ^ 2)) = q11EdgeS000G005082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 3 q11EdgeS000G005082F03LogP3 q11EdgeS000G005082F03LogP4 q11EdgeS000G005082F03LogP3_exact hBridge19
theorem q11EdgeS000G005082F03LogP5_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F03LogP5 := by
  have hBridge1 : q11EdgeS000G005082F03LogP5 = N3.frac (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449) (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625) := rfl
  have hBridge2 : q11EdgeS000G005082F03LogP4 = N3.frac (33133419355587473486444668483083768364028679175134057450813489377504492641) (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625) := rfl
  have hBridge3 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt4 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge8 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge10 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge9.trans hBridge8
  have hInt11 : (2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33133419355587473486444668483083768364028679175134057450813489377504492641 : Int) * (2399200616249890489 : Int) * (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 : Int) = (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449 : Int) * 2764362006149806103663907032898493799487443512154908926040518203173346966818250390625 * 1289432845815811479225 := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogP4 * (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449) (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449 : Int) * 3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 = (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449 : Int) * 3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 := rfl
  have hBridge19 : (q11EdgeS000G005082F03LogP4 * (q11EdgeS000G005082F03LogY ^ 2)) = q11EdgeS000G005082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 4 q11EdgeS000G005082F03LogP4 q11EdgeS000G005082F03LogP5 q11EdgeS000G005082F03LogP4_exact hBridge19
theorem q11EdgeS000G005082F03LogP6_exact : (q11EdgeS000G005082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F03LogP6 := by
  have hBridge1 : q11EdgeS000G005082F03LogP6 = N3.frac (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561) (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625) := rfl
  have hBridge2 : q11EdgeS000G005082F03LogP5 = N3.frac (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449) (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625) := rfl
  have hBridge3 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hInt4 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge8 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge10 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge9.trans hBridge8
  have hInt11 : (3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79493720136391515795571534906332555717259610423097859167669479672556111595395570121756391449 : Int) * (2399200616249890489 : Int) * (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 : Int) = (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561 : Int) * 3564459168454850237796178433622799144839754795489038135685045490290368085212964477200118921027215322265625 * 1289432845815811479225 := rfl
  have hBridge15 : (q11EdgeS000G005082F03LogP5 * (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561) (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561 : Int) * 4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 = (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561 : Int) * 4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 := rfl
  have hBridge19 : (q11EdgeS000G005082F03LogP5 * (q11EdgeS000G005082F03LogY ^ 2)) = q11EdgeS000G005082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03LogY ^ 2) 5 q11EdgeS000G005082F03LogP5 q11EdgeS000G005082F03LogP6 q11EdgeS000G005082F03LogP5_exact hBridge19
def q11EdgeS000G005082F03LogPositive : QI := ⟨((30511965533 : Rat) / 8589934592), ((1952765794113 : Rat) / 549755813888)⟩
theorem q11EdgeS000G005082F03LogPositive_exact : logPos q11EdgeS000G005082F03LogArgument q11EdgeS000G005082F03LogK = q11EdgeS000G005082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082F03LogArgument q11EdgeS000G005082F03LogK q11EdgeS000G005082F03LogDown q11EdgeS000G005082F03LogUp q11EdgeS000G005082F03LogY q11EdgeS000G005082F03LogH0 q11EdgeS000G005082F03LogP6 q11EdgeS000G005082F03LogPositive
    q11EdgeS000G005082F03LogDown_exact q11EdgeS000G005082F03LogUp_exact q11EdgeS000G005082F03LogY_exact q11EdgeS000G005082F03LogH0_exact q11EdgeS000G005082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03LogDown = N3.frac (18728804501) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G005082F03LogUp = N3.frac (1198643488065) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082F03LogY = N3.frac (1548935317) (35908673685) := rfl
  have hBridge7 : q11EdgeS000G005082F03LogH0 = N3.frac (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484) (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375) := rfl
  have hBridge8 : q11EdgeS000G005082F03LogP6 = N3.frac (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561) (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (18728804501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18728804500 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (35908673685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35908673684 rfl
  have hInt15 : (0 : Int) * 35908673685 ≤ (1548935317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1548935317 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G005082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1548935317 : Int) * (10171621268440548731530357562175502864295061092760827855987132644014439323536431789562375285933153031834484 : Int) * (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) = (15755183413835903445126922285691659738741278435249859300295859649877553726179168535014675054789834032174057566071428 : Int) * 35908673685 * 10165309480408276604085397755146501264913374787135405053620314916754012687459194990533672478485021474609375 := rfl
  have hBridge21 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0) = N3.frac (15755183413835903445126922285691659738741278435249859300295859649877553726179168535014675054789834032174057566071428) (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15755183413835903445126922285691659738741278435249859300295859649877553726179168535014675054789834032174057566071428 : Int) * (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) = (31510366827671806890253844571383319477482556870499718600591719299755107452358337070029350109579668064348115132142856 : Int) * 1 * 365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) = N3.frac (31510366827671806890253844571383319477482556870499718600591719299755107452358337070029350109579668064348115132142856) (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (165040958574727865242478074021891885017943495370994175721195854488429867847319185429120622575894339568881965641231600191093657833251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1548935317 : Int) * (190721382339226853311220979196945164869927590703822154131931283837058160499988401206301098532537426782066028561 : Int) * (165040958574727865242478074021891885017943495370994175721195854488429867847319185429120622575894339568881965641231600191093657833251953125 : Int) = (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * 35908673685 * 4596130729374998503024717717916232890180151341086608994904063789245182416358555779087406373970460378725680177993229609619140625 := rfl
  have hBridge31 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) = N3.frac (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837) (165040958574727865242478074021891885017943495370994175721195854488429867847319185429120622575894339568881965641231600191093657833251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (35908673685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1548935317 : Int) * (1548935317 : Int) * (1289432845815811479225 : Int) = (2399200616249890489 : Int) * 35908673685 * 35908673685 := rfl
  have hBridge36 : (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) = N3.frac (2399200616249890489) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G005082F03LogY ^ 2) = (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogY) := pow_two q11EdgeS000G005082F03LogY
  have hBridge38 : (q11EdgeS000G005082F03LogY ^ 2) = N3.frac (2399200616249890489) (1289432845815811479225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1289432845815811479225 - (2399200616249890489 : Int) * 1) * (1289432845815811479225 : Int) = (1287033645199561588736 : Int) * 1 * 1289432845815811479225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2)) = N3.frac (1287033645199561588736) (1289432845815811479225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (165040958574727865242478074021891885017943495370994175721195854488429867847319185429120622575894339568881965641231600191093657833251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1289432845815811479225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (164733872889107350655128245379721977068692633727913324634990020171852582911690923527835228264254166193902147296719686159931801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1287033645199561588736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * 1289432845815811479225 * (164733872889107350655128245379721977068692633727913324634990020171852582911690923527835228264254166193902147296719686159931801600000000000 : Int) = (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * 165040958574727865242478074021891885017943495370994175721195854488429867847319185429120622575894339568881965641231600191093657833251953125 * (1287033645199561588736 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))) = N3.frac (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837) (164733872889107350655128245379721977068692633727913324634990020171852582911690923527835228264254166193902147296719686159931801600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (164733872889107350655128245379721977068692633727913324634990020171852582911690923527835228264254166193902147296719686159931801600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * (82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 : Int) = (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * 1 * 164733872889107350655128245379721977068692633727913324634990020171852582911690923527835228264254166193902147296719686159931801600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2)))) = N3.frac (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837) (82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G005082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G005082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G005082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G005082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198643488065 : Int) * 17179869184 - (18728804501 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS000G005082F03LogUp - q11EdgeS000G005082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198643488064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18728804501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1198643488064 : Int) = (1 : Int) * 1099511627776 * (18728804501 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G005082F03LogUp - q11EdgeS000G005082F03LogDown) / q11EdgeS000G005082F03LogDown) = N3.frac (1) (1198643488064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (576568555111875727292948858829026919740424218047696636222465070601484040190918232347423298924889581678657515538518901559761305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((31510366827671806890253844571383319477482556870499718600591719299755107452358337070029350109579668064348115132142856 : Int) * 82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 - (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * 365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875) * (576568555111875727292948858829026919740424218047696636222465070601484040190918232347423298924889581678657515538518901559761305600000000000 : Int) = (49771925525201469136188232857371812463942332300370930806686145770930272659550373003229982884729443246939427571488175211004997266725636797 : Int) * 365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 * 82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) = N3.frac (49771925525201469136188232857371812463942332300370930806686145770930272659550373003229982884729443246939427571488175211004997266725636797) (576568555111875727292948858829026919740424218047696636222465070601484040190918232347423298924889581678657515538518901559761305600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G005082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (576568555111875727292948858829026919740424218047696636222465070601484040190918232347423298924889581678657515538518901559761305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((49771925525201469136188232857371812463942332300370930806686145770930272659550373003229982884729443246939427571488175211004997266725636797 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 576568555111875727292948858829026919740424218047696636222465070601484040190918232347423298924889581678657515538518901559761305600000000000) * (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 : Int) = (4000012241019124967802988800032564791155531016392719522968579239490663230563226954559943455646042689067394422375427439828472672059441831447811473 : Int) * 576568555111875727292948858829026919740424218047696636222465070601484040190918232347423298924889581678657515538518901559761305600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogK : Rat) * L2.lo)) = N3.frac (4000012241019124967802988800032564791155531016392719522968579239490663230563226954559943455646042689067394422375427439828472672059441831447811473) (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((31510366827671806890253844571383319477482556870499718600591719299755107452358337070029350109579668064348115132142856 : Int) * 82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 + (295415084812288547568528567069470664379418556473871021421965842952370658181486412718805174452944093967043733864063588837 : Int) * 365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875) * (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 : Int) = (9954385105040294654399884045882295684668454254592046423709187281024914513414434867283839485107844262042373982541098149923454272723176103 : Int) * 365022781039017705149322485862987243291214115023351595980751816232657781008322124667860309034583819291965559716796875 * 82366936444553675327564122689860988534346316863956662317495010085926291455845461763917614132127083096951073648359843079965900800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) = N3.frac (9954385105040294654399884045882295684668454254592046423709187281024914513414434867283839485107844262042373982541098149923454272723176103) (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198643488064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9954385105040294654399884045882295684668454254592046423709187281024914513414434867283839485107844262042373982541098149923454272723176103 : Int) * 1198643488064 + (1 : Int) * 115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000) * (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 : Int) = (9954385105136498164593415519692967033714253615418468970891663847589145923863799439120085354631948266631464329346561060770348352723176103 : Int) * 115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 * 1198643488064 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogUp - q11EdgeS000G005082F03LogDown) / q11EdgeS000G005082F03LogDown)) = N3.frac (9954385105136498164593415519692967033714253615418468970891663847589145923863799439120085354631948266631464329346561060770348352723176103) (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G005082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9954385105136498164593415519692967033714253615418468970891663847589145923863799439120085354631948266631464329346561060770348352723176103 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000) * (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 : Int) = (4000012241020064463290609283463526512524854610281130750793724346047799832400885059140759596445622550879806552394702982799644609705111437357574767 : Int) * 115313711022375145458589771765805383948084843609539327244493014120296808038183646469484659784977916335731503107703780311952261120000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogUp - q11EdgeS000G005082F03LogDown) / q11EdgeS000G005082F03LogDown)) + ((q11EdgeS000G005082F03LogK : Rat) * L2.hi)) = N3.frac (4000012241020064463290609283463526512524854610281130750793724346047799832400885059140759596445622550879806552394702982799644609705111437357574767) (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905531588224 : Int) * 1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 ≤ (4000012241019124967802988800032564791155531016392719522968579239490663230563226954559943455646042689067394422375427439828472672059441831447811473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572942960787062370964246569358133852165703759623390692196116551683500844056270144552136746778481757354336384466057844439151125169819470998274048 rfl
  have hInt114 : (4000012241019124967802988800032564791155531016392719522968579239490663230563226954559943455646042689067394422375427439828472672059441831447811473 : Int) * 1099511627776 < ((3905531588224 : Int)+1) * 1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553167498415819908904794170542309350452312291251016800425885539335022671941617028001424383934193206861791575570111885169757674830180529001725951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogK : Rat) * L2.lo))) = N3.frac (3905531588224) 1099511627776 := root129_rdn_cert (3905531588224 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905531588226 : Int)-1) * 1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 < (4000012241020064463290609283463526512524854610281130750793724346047799832400885059140759596445622550879806552394702982799644609705111437357574767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479818714465984685191965409389639037877082117249063613612350696777632791470380085119035654340209431599214932929380717992403836502088227793928191 rfl
  have hInt118 : (4000012241020064463290609283463526512524854610281130750793724346047799832400885059140759596445622550879806552394702982799644609705111437357574767 : Int) * 1099511627776 ≤ (3905531588226 : Int) * 1126110459202882279869040739900443202618016050874407492622002091018523515997887172553561130712674964216127960036169729608908800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646291744736897594677075330510804164740933933625343879009651394240890724527507087434525476372465532616913027106789011616504963497911772206071808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogUp - q11EdgeS000G005082F03LogDown) / q11EdgeS000G005082F03LogDown)) + ((q11EdgeS000G005082F03LogK : Rat) * L2.hi))) = N3.frac (3905531588226) 1099511627776 := root129_rup_cert (3905531588226 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G005082F03LogPositive.lo = N3.frac (30511965533) (8589934592) := rfl
  have hBridge121 : q11EdgeS000G005082F03LogPositive.hi = N3.frac (1952765794113) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905531588224 : Int) * 8589934592 = (30511965533 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogK : Rat) * L2.lo))) = q11EdgeS000G005082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905531588226 : Int) * 549755813888 = (1952765794113 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082F03LogY * q11EdgeS000G005082F03LogP6) / ((1 : Rat) - (q11EdgeS000G005082F03LogY ^ 2))))) + ((q11EdgeS000G005082F03LogUp - q11EdgeS000G005082F03LogDown) / q11EdgeS000G005082F03LogDown)) + ((q11EdgeS000G005082F03LogK : Rat) * L2.hi))) = q11EdgeS000G005082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G005082F03LogValue : QI := ⟨((30511965533 : Rat) / 8589934592), ((1952765794113 : Rat) / 549755813888)⟩
theorem q11EdgeS000G005082F03LogValue_exact : logI q11EdgeS000G005082F03LogArgument = q11EdgeS000G005082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082F03LogArgument q11EdgeS000G005082F03LogK q11EdgeS000G005082F03LogPositive q11EdgeS000G005082F03LogValue q11EdgeS000G005082F03LogK_exact q11EdgeS000G005082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03LogArgument = N3.frac (212929433974290289981362816242820468522361) (6103732857230893568861166513834025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt7 : (0 : Int) * 6103732857230893568861166513834025000000 < (212929433974290289981362816242820468522361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212929433974290289981362816242820468522360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F03LogPositive.lo = N3.frac (30511965533) (8589934592) := rfl
  have hBridge10 : q11EdgeS000G005082F03LogPositive.hi = N3.frac (1952765794113) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G005082F03LogValue.lo = N3.frac (30511965533) (8589934592) := rfl
  have hBridge12 : q11EdgeS000G005082F03LogValue.hi = N3.frac (1952765794113) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30511965533 : Int) * 8589934592 = (30511965533 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS000G005082F03LogPositive.lo = q11EdgeS000G005082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952765794113 : Int) * 549755813888 = (1952765794113 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G005082F03LogPositive.hi = q11EdgeS000G005082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082F03AtanMagnitude : Rat := ((461442157139535025269 : Rat) / 754711006250000000)
def q11EdgeS000G005082F03AtanReduced : Rat := ((754711006250000000 : Rat) / 461442157139535025269)
def q11EdgeS000G005082F03AtanRatio : Rat := ((754711006250000000 : Rat) / 461442157139535025269)
def q11EdgeS000G005082F03AtanDown : Rat := ((1798304541 : Rat) / 1099511627776)
def q11EdgeS000G005082F03AtanUp : Rat := ((899152271 : Rat) / 549755813888)
def q11EdgeS000G005082F03AtanIndex : Nat := 0
theorem q11EdgeS000G005082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082F03AtanArgument = q11EdgeS000G005082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082F03AtanArgument = N3.frac (461442157139535025269) (754711006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (0 : Int) * 754711006250000000 ≤ (461442157139535025269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461442157139535025269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082F03AtanMagnitude = N3.frac (461442157139535025269) (754711006250000000) := rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (461442157139535025269 : Int) * 754711006250000000 = (461442157139535025269 : Int) * 754711006250000000 := rfl
  have hBridge11 : q11EdgeS000G005082F03AtanArgument = q11EdgeS000G005082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082F03AtanMagnitude = q11EdgeS000G005082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G005082F03AtanMagnitude = N3.frac (461442157139535025269) (754711006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt5 : (1 : Int) * 754711006250000000 < (461442157139535025269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460687446133285025268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (754711006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 754711006250000000 * (461442157139535025269 : Int) = (754711006250000000 : Int) * 1 * (461442157139535025269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082F03AtanMagnitude) = N3.frac (754711006250000000) (461442157139535025269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082F03AtanReduced = N3.frac (754711006250000000) (461442157139535025269) := rfl
  have hInt14 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (754711006250000000 : Int) * 461442157139535025269 = (754711006250000000 : Int) * 461442157139535025269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082F03AtanMagnitude) = q11EdgeS000G005082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082F03AtanIndex_exact : atIdx q11EdgeS000G005082F03AtanReduced = q11EdgeS000G005082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G005082F03AtanReduced = N3.frac (754711006250000000) (461442157139535025269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (461442157139535025269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461442157139535025268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (754711006250000000 : Int) * 8 < (1 : Int) * 461442157139535025269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455404469089535025268 rfl
  have hBridge13 : q11EdgeS000G005082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082F03AtanIndex]
theorem q11EdgeS000G005082F03AtanRatio_exact : (q11EdgeS000G005082F03AtanReduced - (q11EdgeS000G005082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082F03AtanReduced * ((q11EdgeS000G005082F03AtanIndex : Rat) / 4)) = q11EdgeS000G005082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G005082F03AtanReduced = N3.frac (754711006250000000) (461442157139535025269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((754711006250000000 : Int) * 1 - (0 : Int) * 461442157139535025269) * (461442157139535025269 : Int) = (754711006250000000 : Int) * 461442157139535025269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082F03AtanReduced - ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (754711006250000000) (461442157139535025269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (754711006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 461442157139535025269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082F03AtanReduced * ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082F03AtanReduced * ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (754711006250000000 : Int) * 1 * (461442157139535025269 : Int) = (754711006250000000 : Int) * 461442157139535025269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F03AtanReduced - ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F03AtanReduced * ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (754711006250000000) (461442157139535025269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082F03AtanRatio = N3.frac (754711006250000000) (461442157139535025269) := rfl
  have hInt35 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (461442157139535025269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (754711006250000000 : Int) * 461442157139535025269 = (754711006250000000 : Int) * 461442157139535025269 := rfl
  have hBridge38 : ((q11EdgeS000G005082F03AtanReduced - ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082F03AtanReduced * ((q11EdgeS000G005082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082F03AtanDown_exact : rdn q11EdgeS000G005082F03AtanRatio = q11EdgeS000G005082F03AtanDown := by
  have hBridge1 : q11EdgeS000G005082F03AtanRatio = N3.frac (754711006250000000) (461442157139535025269) := rfl
  have hInt2 : 0 < (461442157139535025269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1798304541 : Int) * 461442157139535025269 ≤ (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389539003030207553471 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 < ((1798304541 : Int)+1) * 461442157139535025269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71903154109327471797 rfl
  have hBridge5 : (rdn q11EdgeS000G005082F03AtanRatio) = N3.frac (1798304541) 1099511627776 := root129_rdn_cert (1798304541 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1798304541 : Int) * 1099511627776 = (1798304541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082F03AtanRatio) = q11EdgeS000G005082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082F03AtanUp_exact : rup q11EdgeS000G005082F03AtanRatio = q11EdgeS000G005082F03AtanUp := by
  have hBridge1 : q11EdgeS000G005082F03AtanRatio = N3.frac (754711006250000000) (461442157139535025269) := rfl
  have hInt2 : 0 < (461442157139535025269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1798304542 : Int)-1) * 461442157139535025269 < (754711006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389539003030207553470 rfl
  have hInt4 : (754711006250000000 : Int) * 1099511627776 ≤ (1798304542 : Int) * 461442157139535025269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71903154109327471798 rfl
  have hBridge5 : (rup q11EdgeS000G005082F03AtanRatio) = N3.frac (1798304542) 1099511627776 := root129_rup_cert (1798304542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082F03AtanUp = N3.frac (899152271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1798304542 : Int) * 549755813888 = (899152271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082F03AtanRatio) = q11EdgeS000G005082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082F03AtanH0 : Rat := ((90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367 : Rat) / (35 * 2 ^ 400))
def q11EdgeS000G005082F03AtanH1 : Rat := ((74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259 : Rat) / (105 * 2 ^ 320))
def q11EdgeS000G005082F03AtanH2 : Rat := ((12367905821752816797405074972550708747062847971692896916148501951052346207 : Rat) / (35 * 2 ^ 240))
def q11EdgeS000G005082F03AtanH3 : Rat := ((1461498596580905399207766034748666539168815283845 : Rat) / (7 * 2 ^ 160))
def q11EdgeS000G005082F03AtanH4 : Rat := ((1208923173697083753707437 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G005082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082F03AtanP1 : Rat := ((3233899222181220681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082F03AtanP2 : Rat := ((10458104179224304122625261299222103761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082F03AtanP3 : Rat := ((33820454970683650426977199557954327918349148355821081241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082F03AtanP4 : Rat := ((109371943023508855805438659628149993842047572664512918857280621158650345121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082F03AtanP5 : Rat := ((353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082F03AtanP6 : Rat := ((1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082F03AtanH6_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 6 0 = q11EdgeS000G005082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082F03AtanH5_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 5 1 = q11EdgeS000G005082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3233899222181220681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH6)) = q11EdgeS000G005082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F03AtanDown ^ 2) 5 0 q11EdgeS000G005082F03AtanH6 q11EdgeS000G005082F03AtanH5 q11EdgeS000G005082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a57fafb9cd1e6498 : q11EdgeS000G005082F03AtanH4 = N3.frac (1208923173697083753707437) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanH4_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 4 2 = q11EdgeS000G005082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH4 = N3.frac (1208923173697083753707437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a57fafb9cd1e6498
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3233899222181220681 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-293990838380110971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH5) = N3.frac (-293990838380110971) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-293990838380110971 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208923173697083753707437 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH5)) = N3.frac (1208923173697083753707437) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208923173697083753707437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208923173697083753707437 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH5)) = q11EdgeS000G005082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F03AtanDown ^ 2) 4 1 q11EdgeS000G005082F03AtanH5 q11EdgeS000G005082F03AtanH4 q11EdgeS000G005082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a85244299638793d : q11EdgeS000G005082F03AtanH3 = N3.frac (1461498596580905399207766034748666539168815283845) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanH3_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 3 3 = q11EdgeS000G005082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH3 = N3.frac (1461498596580905399207766034748666539168815283845) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a85244299638793d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F03AtanH4 = N3.frac (1208923173697083753707437) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a57fafb9cd1e6498
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3233899222181220681 : Int) * (1208923173697083753707437 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-434392856788427988399709659497212445322733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH4) = N3.frac (-434392856788427988399709659497212445322733) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-434392856788427988399709659497212445322733 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461498596580905399207766034748666539168815283845 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH4)) = N3.frac (1461498596580905399207766034748666539168815283845) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461498596580905399207766034748666539168815283845 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461498596580905399207766034748666539168815283845 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH4)) = q11EdgeS000G005082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F03AtanDown ^ 2) 3 2 q11EdgeS000G005082F03AtanH4 q11EdgeS000G005082F03AtanH3 q11EdgeS000G005082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82bd54efe50769e0 : q11EdgeS000G005082F03AtanH2 = N3.frac (12367905821752816797405074972550708747062847971692896916148501951052346207) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanH2_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 2 4 = q11EdgeS000G005082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH2 = N3.frac (12367905821752816797405074972550708747062847971692896916148501951052346207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82bd54efe50769e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F03AtanH3 = N3.frac (1461498596580905399207766034748666539168815283845) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a85244299638793d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-3233899222181220681 : Int) * (1461498596580905399207766034748666539168815283845 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-4726339174701935601506529944172745907861287287158140548291599198445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH3) = N3.frac (-4726339174701935601506529944172745907861287287158140548291599198445) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-4726339174701935601506529944172745907861287287158140548291599198445 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12367905821752816797405074972550708747062847971692896916148501951052346207 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH3)) = N3.frac (12367905821752816797405074972550708747062847971692896916148501951052346207) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12367905821752816797405074972550708747062847971692896916148501951052346207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12367905821752816797405074972550708747062847971692896916148501951052346207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH3)) = q11EdgeS000G005082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F03AtanDown ^ 2) 2 3 q11EdgeS000G005082F03AtanH3 q11EdgeS000G005082F03AtanH2 q11EdgeS000G005082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a84e5ae68e04ea43 : q11EdgeS000G005082F03AtanH1 = N3.frac (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanH1_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 1 5 = q11EdgeS000G005082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH1 = N3.frac (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a84e5ae68e04ea43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F03AtanH2 = N3.frac (12367905821752816797405074972550708747062847971692896916148501951052346207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82bd54efe50769e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-3233899222181220681 : Int) * (12367905821752816797405074972550708747062847971692896916148501951052346207 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-39996561016977025232998713646277395092056834586937323419288495197980895900791485800280306967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH2) = N3.frac (-39996561016977025232998713646277395092056834586937323419288495197980895900791485800280306967) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-39996561016977025232998713646277395092056834586937323419288495197980895900791485800280306967 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH2)) = N3.frac (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH2)) = q11EdgeS000G005082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F03AtanDown ^ 2) 1 4 q11EdgeS000G005082F03AtanH2 q11EdgeS000G005082F03AtanH1 q11EdgeS000G005082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_118685e4a0fe5115 : q11EdgeS000G005082F03AtanH0 = N3.frac (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanH0_exact : hsum (-q11EdgeS000G005082F03AtanDown ^ 2) 0 6 = q11EdgeS000G005082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge8 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (-3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082F03AtanH0 = N3.frac (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_118685e4a0fe5115
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082F03AtanH1 = N3.frac (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a84e5ae68e04ea43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-3233899222181220681 : Int) * (74759426267548801952750060719793385178909382111979086136176198408292096459634716876346272201859259 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-80588150152446796207134994737601361385751229687282382866557754111616319500367825025979724093255516291276267460711793 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH1) = N3.frac (-80588150152446796207134994737601361385751229687282382866557754111616319500367825025979724093255516291276267460711793) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-80588150152446796207134994737601361385751229687282382866557754111616319500367825025979724093255516291276267460711793 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH1)) = N3.frac (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082F03AtanDown ^ 2)) * q11EdgeS000G005082F03AtanH1)) = q11EdgeS000G005082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082F03AtanDown ^ 2) 0 5 q11EdgeS000G005082F03AtanH1 q11EdgeS000G005082F03AtanH0 q11EdgeS000G005082F03AtanH1_exact hBridge33
theorem q11EdgeS000G005082F03AtanP0_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0248ae69c36cd9aa : q11EdgeS000G005082F03AtanP1 = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanP1_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP1 = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0248ae69c36cd9aa
  have hBridge2 : q11EdgeS000G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge10 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3233899222181220681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03AtanP0 * (q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3233899222181220681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3233899222181220681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F03AtanP0 * (q11EdgeS000G005082F03AtanDown ^ 2)) = q11EdgeS000G005082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03AtanDown ^ 2) 0 q11EdgeS000G005082F03AtanP0 q11EdgeS000G005082F03AtanP1 q11EdgeS000G005082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9953d1bda441a28 : q11EdgeS000G005082F03AtanP2 = N3.frac (10458104179224304122625261299222103761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanP2_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP2 = N3.frac (10458104179224304122625261299222103761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9953d1bda441a28
  have hBridge2 : q11EdgeS000G005082F03AtanP1 = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0248ae69c36cd9aa
  have hBridge3 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge10 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3233899222181220681 : Int) * (3233899222181220681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10458104179224304122625261299222103761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03AtanP1 * (q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (10458104179224304122625261299222103761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10458104179224304122625261299222103761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10458104179224304122625261299222103761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F03AtanP1 * (q11EdgeS000G005082F03AtanDown ^ 2)) = q11EdgeS000G005082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03AtanDown ^ 2) 1 q11EdgeS000G005082F03AtanP1 q11EdgeS000G005082F03AtanP2 q11EdgeS000G005082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a83b5ac64ed351b : q11EdgeS000G005082F03AtanP3 = N3.frac (33820454970683650426977199557954327918349148355821081241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanP3_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP3 = N3.frac (33820454970683650426977199557954327918349148355821081241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a83b5ac64ed351b
  have hBridge2 : q11EdgeS000G005082F03AtanP2 = N3.frac (10458104179224304122625261299222103761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9953d1bda441a28
  have hBridge3 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge10 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10458104179224304122625261299222103761 : Int) * (3233899222181220681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (33820454970683650426977199557954327918349148355821081241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03AtanP2 * (q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (33820454970683650426977199557954327918349148355821081241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33820454970683650426977199557954327918349148355821081241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (33820454970683650426977199557954327918349148355821081241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F03AtanP2 * (q11EdgeS000G005082F03AtanDown ^ 2)) = q11EdgeS000G005082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03AtanDown ^ 2) 2 q11EdgeS000G005082F03AtanP2 q11EdgeS000G005082F03AtanP3 q11EdgeS000G005082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9d3d33e352cf6c2 : q11EdgeS000G005082F03AtanP4 = N3.frac (109371943023508855805438659628149993842047572664512918857280621158650345121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanP4_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP4 = N3.frac (109371943023508855805438659628149993842047572664512918857280621158650345121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9d3d33e352cf6c2
  have hBridge2 : q11EdgeS000G005082F03AtanP3 = N3.frac (33820454970683650426977199557954327918349148355821081241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a83b5ac64ed351b
  have hBridge3 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge10 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33820454970683650426977199557954327918349148355821081241 : Int) * (3233899222181220681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (109371943023508855805438659628149993842047572664512918857280621158650345121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03AtanP3 * (q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (109371943023508855805438659628149993842047572664512918857280621158650345121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109371943023508855805438659628149993842047572664512918857280621158650345121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (109371943023508855805438659628149993842047572664512918857280621158650345121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F03AtanP3 * (q11EdgeS000G005082F03AtanDown ^ 2)) = q11EdgeS000G005082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03AtanDown ^ 2) 3 q11EdgeS000G005082F03AtanP3 q11EdgeS000G005082F03AtanP4 q11EdgeS000G005082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7afd43449e4beb0b : q11EdgeS000G005082F03AtanP5 = N3.frac (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanP5_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP5 = N3.frac (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7afd43449e4beb0b
  have hBridge2 : q11EdgeS000G005082F03AtanP4 = N3.frac (109371943023508855805438659628149993842047572664512918857280621158650345121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9d3d33e352cf6c2
  have hBridge3 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge10 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109371943023508855805438659628149993842047572664512918857280621158650345121 : Int) * (3233899222181220681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03AtanP4 * (q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F03AtanP4 * (q11EdgeS000G005082F03AtanDown ^ 2)) = q11EdgeS000G005082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03AtanDown ^ 2) 4 q11EdgeS000G005082F03AtanP4 q11EdgeS000G005082F03AtanP5 q11EdgeS000G005082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a082370bcfb710e7 : q11EdgeS000G005082F03AtanP6 = N3.frac (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanP6_exact : (q11EdgeS000G005082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G005082F03AtanP6 = N3.frac (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a082370bcfb710e7
  have hBridge2 : q11EdgeS000G005082F03AtanP5 = N3.frac (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7afd43449e4beb0b
  have hBridge3 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1798304541 : Int) * (1798304541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3233899222181220681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082F03AtanDown ^ 2) = (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanDown) := pow_two q11EdgeS000G005082F03AtanDown
  have hBridge10 : (q11EdgeS000G005082F03AtanDown ^ 2) = N3.frac (3233899222181220681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353697841472174074496331738598789471786642984780958462854168945489250225631307020445712647401 : Int) * (3233899222181220681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082F03AtanP5 * (q11EdgeS000G005082F03AtanDown ^ 2)) = N3.frac (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082F03AtanP5 * (q11EdgeS000G005082F03AtanDown ^ 2)) = q11EdgeS000G005082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082F03AtanDown ^ 2) 5 q11EdgeS000G005082F03AtanP5 q11EdgeS000G005082F03AtanP6 q11EdgeS000G005082F03AtanP5_exact hBridge19
def q11EdgeS000G005082F03AtanSeries : QI := ⟨((2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Rat) / (455 * 2 ^ 520)), ((2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G005082F03AtanShifted : QI := ⟨((2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Rat) / (455 * 2 ^ 520)), ((2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G005082F03AtanPositive : QI := ⟨((46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493 : Rat) / (8678436279296875 * 2 ^ 520)), ((46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS000G005082F03AtanValue : QI := ⟨((215663815405 : Rat) / 137438953472), ((862655261621 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_10a4cba017b3e571 : q11EdgeS000G005082F03AtanSeries.lo = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9817b688e16b654f : q11EdgeS000G005082F03AtanSeries.hi = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanSeries_exact : atser q11EdgeS000G005082F03AtanRatio = q11EdgeS000G005082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082F03AtanRatio q11EdgeS000G005082F03AtanDown q11EdgeS000G005082F03AtanUp q11EdgeS000G005082F03AtanH0 q11EdgeS000G005082F03AtanP6 q11EdgeS000G005082F03AtanSeries
    q11EdgeS000G005082F03AtanDown_exact q11EdgeS000G005082F03AtanUp_exact q11EdgeS000G005082F03AtanH0_exact q11EdgeS000G005082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03AtanDown = N3.frac (1798304541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082F03AtanUp = N3.frac (899152271) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082F03AtanH0 = N3.frac (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_118685e4a0fe5115
  have hBridge7 : q11EdgeS000G005082F03AtanP6 = N3.frac (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a082370bcfb710e7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1798304541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1798304541 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (1798304541 : Int) * (90378665144891648191160963885110678000178316997793135666690210921168555154269941444212561385080730844740319742778701556367 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (162528363939577073895139197416531534535309466266868882848038068739785205760332591238931547308031927929695282959230890966898543562547 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanH0) = N3.frac (162528363939577073895139197416531534535309466266868882848038068739785205760332591238931547308031927929695282959230890966898543562547) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1798304541 : Int) * (1143823174424040437862074679639302612623402312327705141844290780745392414023022036330837336830907191514322100081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) = N3.frac (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) / (13 : Rat)) = N3.frac (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((162528363939577073895139197416531534535309466266868882848038068739785205760332591238931547308031927929695282959230890966898543562547 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanH0) - ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) / (13 : Rat))) = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((162528363939577073895139197416531534535309466266868882848038068739785205760332591238931547308031927929695282959230890966898543562547 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2056942408667786978974997228076478130353828301128812436687637225938874542964552606476811761155366951649762099112318767821 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (2554301562621613411968815312646894890205073330984881594273647529865877700251019213391001035512345476315712033745453212297674554379942042658776204916198347271 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanH0) + ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) / (13 : Rat))) = N3.frac (2554301562621613411968815312646894890205073330984881594273647529865877700251019213391001035512345476315712033745453212297674554379942042658776204916198347271) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((899152271 : Int) * 1099511627776 - (1798304541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082F03AtanUp - q11EdgeS000G005082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((2554301562621613411968815312646894890205073330984881594273647529865877700251019213391001035512345476315712033745453212297674554379942042658776204916198347271 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanH0) + ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F03AtanUp - q11EdgeS000G005082F03AtanDown)) = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082F03AtanSeries.lo = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10a4cba017b3e571
  have hBridge52 : q11EdgeS000G005082F03AtanSeries.hi = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9817b688e16b654f
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanH0) - ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) / (13 : Rat))) = q11EdgeS000G005082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanH0) + ((q11EdgeS000G005082F03AtanDown * q11EdgeS000G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G005082F03AtanUp - q11EdgeS000G005082F03AtanDown)) = q11EdgeS000G005082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_50290d76647d0503 : q11EdgeS000G005082F03AtanShifted.lo = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_840c0799a4a13650 : q11EdgeS000G005082F03AtanShifted.hi = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanShifted_exact : atanS q11EdgeS000G005082F03AtanReduced = q11EdgeS000G005082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082F03AtanReduced q11EdgeS000G005082F03AtanRatio q11EdgeS000G005082F03AtanIndex q11EdgeS000G005082F03AtanSeries q11EdgeS000G005082F03AtanShifted
    q11EdgeS000G005082F03AtanIndex_exact q11EdgeS000G005082F03AtanRatio_exact q11EdgeS000G005082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03AtanSeries.lo = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10a4cba017b3e571
  have hBridge5 : q11EdgeS000G005082F03AtanSeries.hi = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9817b688e16b654f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082F03AtanSeries.lo) = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082F03AtanSeries.hi) = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082F03AtanShifted.lo = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50290d76647d0503
  have hBridge17 : q11EdgeS000G005082F03AtanShifted.hi = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_840c0799a4a13650
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082F03AtanSeries.lo) = q11EdgeS000G005082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082F03AtanSeries.hi) = q11EdgeS000G005082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_468ba840ea9ac2bd : q11EdgeS000G005082F03AtanPositive.lo = N3.frac (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3219dbb08580c9cb : q11EdgeS000G005082F03AtanPositive.hi = N3.frac (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082F03AtanPositive_exact : atanP q11EdgeS000G005082F03AtanMagnitude = q11EdgeS000G005082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082F03AtanMagnitude q11EdgeS000G005082F03AtanReduced q11EdgeS000G005082F03AtanShifted q11EdgeS000G005082F03AtanPositive
    q11EdgeS000G005082F03AtanReduced_exact q11EdgeS000G005082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03AtanMagnitude = N3.frac (461442157139535025269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (1 : Int) * 754711006250000000 < (461442157139535025269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460687446133285025268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082F03AtanShifted.lo = N3.frac (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50290d76647d0503
  have hBridge24 : q11EdgeS000G005082F03AtanShifted.hi = N3.frac (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_840c0799a4a13650
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (2554301564042009002362591777925521629760964000100493749186209403506794116880563354553994392667084753209600880623174465957914567797370871592852374730560377351 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F03AtanShifted.hi) = N3.frac (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (2554301562621613411968815312646894746219104724239793066023841564512408575483038134374130467377739660594494026226770758920851273504255427175429267053884599801 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F03AtanShifted.lo) = N3.frac (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082F03AtanPositive.lo = N3.frac (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_468ba840ea9ac2bd
  have hBridge46 : q11EdgeS000G005082F03AtanPositive.hi = N3.frac (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3219dbb08580c9cb
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082F03AtanShifted.hi) = q11EdgeS000G005082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082F03AtanShifted.lo) = q11EdgeS000G005082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082F03AtanValue_exact : atanI q11EdgeS000G005082F03AtanArgument = q11EdgeS000G005082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082F03AtanArgument q11EdgeS000G005082F03AtanMagnitude q11EdgeS000G005082F03AtanPositive q11EdgeS000G005082F03AtanValue
    q11EdgeS000G005082F03AtanMagnitude_exact q11EdgeS000G005082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03AtanArgument = N3.frac (461442157139535025269) (754711006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754711006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754711006249999999 rfl
  have hInt7 : (0 : Int) * 754711006250000000 ≤ (461442157139535025269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461442157139535025269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082F03AtanPositive.lo = N3.frac (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_468ba840ea9ac2bd
  have hBridge10 : q11EdgeS000G005082F03AtanPositive.hi = N3.frac (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3219dbb08580c9cb
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1725310523240 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9392167933778768527598686048518050801798100234490486400025265362492296323434829620213369482926114199883482258487252641577563848921623440914355835716158742627401502522605568 rfl
  have hInt13 : (46741933045778714073489306465941006030918089353581609502940314259920888849334062023115903769074936954258848615664386516361654947471060069006775376862064700530127213589937493 : Int) * 1099511627776 < ((1725310523240 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20395686598076122489521340192613101483373342384501403184272686087182521223847708829224388357239613630189586567073544004606313185645933635870933765347162857372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS000G005082F03AtanPositive.lo) = N3.frac (1725310523240) 1099511627776 := root129_rdn_cert (1725310523240 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1725310523242 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9392168097539230648971037402426272837294598869308832304744615626814009724729599013701776519053033043103308903385490759987803801747724299652618345738123095210893466849509375 rfl
  have hInt17 : (46741933045805805969512150471595859764635698214261537051688451743382409911128032653857088371743778866564766707355380936667359786195214063003102765034717011090101940403847851 : Int) * 1099511627776 ≤ (1725310523242 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20395686434315660368148988838704879447876843749683057279553335822860807822552939435735981321112694786969759922175305886196073232819832777132671255325198504789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS000G005082F03AtanPositive.hi) = N3.frac (1725310523242) 1099511627776 := root129_rup_cert (1725310523242 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082F03AtanValue.lo = N3.frac (215663815405) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G005082F03AtanValue.hi = N3.frac (862655261621) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725310523240 : Int) * 137438953472 = (215663815405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082F03AtanPositive.lo) = q11EdgeS000G005082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725310523242 : Int) * 549755813888 = (862655261621 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082F03AtanPositive.hi) = q11EdgeS000G005082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082F03 : EV := ⟨⟨((5056288311267 : Rat) / 1099511627776), ((2528144155637 : Rat) / 549755813888)⟩, ⟨((30511965533 : Rat) / 17179869184), ((1952765794113 : Rat) / 1099511627776)⟩, ⟨((215663815405 : Rat) / 137438953472), ((862655261621 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G005082F03AtU_exact : edge q11EdgeS000G005082F03U q11EdgeS000G005082Y = q11EdgeS000G005082F03 := by
  refine q11Edge082_exact q11EdgeS000G005082F03U q11EdgeS000G005082Y q11EdgeS000G005082F03LogArgument q11EdgeS000G005082F03AtanArgument q11EdgeS000G005082F03LogValue q11EdgeS000G005082F03AtanValue q11EdgeS000G005082F03
    q11EdgeS000G005082F03LogArgument_exact q11EdgeS000G005082F03AtanArgument_exact q11EdgeS000G005082F03LogValue_exact q11EdgeS000G005082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082F03U = N3.frac (461442157139535025269) (78126390273907405000) := rfl
  have hBridge5 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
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
  have hInt17 : 0 < (78126390273907405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78126390273907404999 rfl
  have hInt18 : (0 : Int) * 78126390273907405000 ≤ (461442157139535025269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461442157139535025269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082F03LogValue.lo = N3.frac (30511965533) (8589934592) := rfl
  have hBridge25 : q11EdgeS000G005082F03LogValue.hi = N3.frac (1952765794113) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (30511965533 : Int) * (17179869184 : Int) = (30511965533 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) = N3.frac (30511965533) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952765794113 : Int) * (1099511627776 : Int) = (1952765794113 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) = N3.frac (1952765794113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082F03AtanValue.lo = N3.frac (215663815405) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G005082F03AtanValue.hi = N3.frac (862655261621) (549755813888) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((30511965533 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (13332096349 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) - (1 : Rat)) = N3.frac (13332096349) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1342201164723859146428907520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (461442157139535025269 : Int) * (13332096349 : Int) * (1342201164723859146428907520000 : Int) = (6151991298474679193946457642881 : Int) * 78126390273907405000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) - (1 : Rat))) = N3.frac (6151991298474679193946457642881) (1342201164723859146428907520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134220116472385914642890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (215663815405 : Int) * (134220116472385914642890752 : Int) = (2034548189200272516015625 : Int) * 15625278054781481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.lo) = N3.frac (2034548189200272516015625) (134220116472385914642890752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1342201164723859146428907520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134220116472385914642890752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1342201164723859146428907520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6151991298474679193946457642881 : Int) * 134220116472385914642890752 + (2034548189200272516015625 : Int) * 1342201164723859146428907520000) * (1342201164723859146428907520000 : Int) = (6172336780366681919106613892881 : Int) * 1342201164723859146428907520000 * 134220116472385914642890752 := rfl
  have hBridge57 : ((q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.lo)) = N3.frac (6172336780366681919106613892881) (1342201164723859146428907520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952765794113 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853254166337 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) - (1 : Rat)) = N3.frac (853254166337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (461442157139535025269 : Int) * (853254166337 : Int) * (85900874542326985371450081280000 : Int) = (393727443102840910569712824169653 : Int) * 78126390273907405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) - (1 : Rat))) = N3.frac (393727443102840910569712824169653) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (862655261621 : Int) * (536880465889543658571563008 : Int) = (8138192756810523951640625 : Int) * 15625278054781481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.hi) = N3.frac (8138192756810523951640625) (536880465889543658571563008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536880465889543658571563008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2962099122149206392118968320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((393727443102840910569712824169653 : Int) * 536880465889543658571563008 + (8138192756810523951640625 : Int) * 85900874542326985371450081280000) * (2962099122149206392118968320000 : Int) = (13621708756687261875930183592057 : Int) * 85900874542326985371450081280000 * 536880465889543658571563008 := rfl
  have hBridge77 : ((q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.hi)) = N3.frac (13621708756687261875930183592057) (2962099122149206392118968320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1342201164723859146428907520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5056288311267 : Int) * 1342201164723859146428907520000 ≤ (6172336780366681919106613892881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 443179152747719076607380422656 rfl
  have hInt80 : (6172336780366681919106613892881 : Int) * 1099511627776 < ((5056288311267 : Int)+1) * 1342201164723859146428907520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899022011976140069821527097343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.lo))) = N3.frac (5056288311267) 1099511627776 := root129_rdn_cert (5056288311267 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2962099122149206392118968320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5056288311274 : Int)-1) * 2962099122149206392118968320000 < (13621708756687261875930183592057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757891824028132589332942815231 rfl
  have hInt84 : (13621708756687261875930183592057 : Int) * 1099511627776 ≤ (5056288311274 : Int) * 2962099122149206392118968320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204207298121073802786025504768 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.hi))) = N3.frac (5056288311274) 1099511627776 := root129_rup_cert (5056288311274 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082F03.g.lo = N3.frac (5056288311267) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5056288311267 : Int) * 1099511627776 = (5056288311267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.lo))) = q11EdgeS000G005082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082F03.g.hi = N3.frac (2528144155637) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5056288311274 : Int) * 549755813888 = (2528144155637 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082F03AtanValue.hi))) = q11EdgeS000G005082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082F03.l.lo = N3.frac (30511965533) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30511965533 : Int) * 17179869184 = (30511965533 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.lo) = q11EdgeS000G005082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082F03.l.hi = N3.frac (1952765794113) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952765794113 : Int) * 1099511627776 = (1952765794113 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082F03LogValue.hi) = q11EdgeS000G005082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082F03.a.lo = N3.frac (215663815405) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215663815405 : Int) * 137438953472 = (215663815405 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G005082F03AtanValue.lo = q11EdgeS000G005082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082F03.a.hi = N3.frac (862655261621) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862655261621 : Int) * 549755813888 = (862655261621 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G005082F03AtanValue.hi = q11EdgeS000G005082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082F03_exact : edge (q11EdgeS000G005082X + frequencyEdge 3) q11EdgeS000G005082Y = q11EdgeS000G005082F03 := by
  rw [q11EdgeS000G005082F03U_exact]
  exact q11EdgeS000G005082F03AtU_exact

end Li2Lean.P0.Q11Data
end
