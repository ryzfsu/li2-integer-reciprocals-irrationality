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
def q11EdgeS000G005082P03U : Rat := ((34792699314916744911 : Rat) / 19531597568476851250)
def q11EdgeS000G005082P03LogArgument : Rat := ((1210567524912142811140157209589844397921 : Rat) / 381483303576930848053822907114626562500)
def q11EdgeS000G005082P03AtanArgument : Rat := ((34792699314916744911 : Rat) / 188677751562500000)
theorem q11EdgeS000G005082P03U_exact : q11EdgeS000G005082X - pinnedEdge 3 = q11EdgeS000G005082P03U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (20 : Int) * 78126390273907405000) * (19531597568476851250 : Int) = (34792699314916744911 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 3) = N3.frac (34792699314916744911) (19531597568476851250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P03U = N3.frac (34792699314916744911) (19531597568476851250) := rfl
  have hInt9 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34792699314916744911 : Int) * 19531597568476851250 = (34792699314916744911 : Int) * 19531597568476851250 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 3) = q11EdgeS000G005082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P03LogArgument_exact : q11EdgeS000G005082P03U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P03LogArgument := by
  have hBridge1 : q11EdgeS000G005082P03U = N3.frac (34792699314916744911) (19531597568476851250) := rfl
  have hInt2 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34792699314916744911 : Int) * (34792699314916744911 : Int) * (381483303576930848053822907114626562500 : Int) = (1210531925618208130668965803339844397921 : Int) * 19531597568476851250 * 19531597568476851250 := rfl
  have hBridge6 : (q11EdgeS000G005082P03U * q11EdgeS000G005082P03U) = N3.frac (1210531925618208130668965803339844397921) (381483303576930848053822907114626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03U ^ 2) = (q11EdgeS000G005082P03U * q11EdgeS000G005082P03U) := pow_two q11EdgeS000G005082P03U
  have hBridge8 : (q11EdgeS000G005082P03U ^ 2) = N3.frac (1210531925618208130668965803339844397921) (381483303576930848053822907114626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1210531925618208130668965803339844397921 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 381483303576930848053822907114626562500) * (381483303576930848053822907114626562500 : Int) = (1210567524912142811140157209589844397921 : Int) * 381483303576930848053822907114626562500 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P03U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (1210567524912142811140157209589844397921) (381483303576930848053822907114626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P03LogArgument = N3.frac (1210567524912142811140157209589844397921) (381483303576930848053822907114626562500) := rfl
  have hInt23 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1210567524912142811140157209589844397921 : Int) * 381483303576930848053822907114626562500 = (1210567524912142811140157209589844397921 : Int) * 381483303576930848053822907114626562500 := rfl
  have hBridge26 : ((q11EdgeS000G005082P03U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P03AtanArgument_exact : q11EdgeS000G005082P03U / q11EdgeS000G005082Y = q11EdgeS000G005082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P03U = N3.frac (34792699314916744911) (19531597568476851250) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188677751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34792699314916744911 : Int) * 15625278054781481 * (188677751562500000 : Int) = (34792699314916744911 : Int) * 19531597568476851250 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P03U / q11EdgeS000G005082Y) = N3.frac (34792699314916744911) (188677751562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P03AtanArgument = N3.frac (34792699314916744911) (188677751562500000) := rfl
  have hInt10 : (188677751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (188677751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34792699314916744911 : Int) * 188677751562500000 = (34792699314916744911 : Int) * 188677751562500000 := rfl
  have hBridge13 : (q11EdgeS000G005082P03U / q11EdgeS000G005082Y) = q11EdgeS000G005082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P03LogK : Int := 2
def q11EdgeS000G005082P03LogDown : Rat := ((872274787237 : Rat) / 1099511627776)
def q11EdgeS000G005082P03LogUp : Rat := ((436137393619 : Rat) / 549755813888)
def q11EdgeS000G005082P03LogY : Rat := ((-227236840539 : Rat) / 1971786415013)
theorem q11EdgeS000G005082P03LogK_exact : logRed q11EdgeS000G005082P03LogArgument = q11EdgeS000G005082P03LogK := by
  have hBridge1 : q11EdgeS000G005082P03LogArgument = N3.frac (1210567524912142811140157209589844397921) (381483303576930848053822907114626562500) := rfl
  have hInt2 : (381483303576930848053822907114626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (70981931536052010104966146020991662981 : Int) * 1210567524912142811140157209589844397921 + (-225248183517822355753075039328763520553 : Int) * 381483303576930848053822907114626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P03LogArgument.num = (1210567524912142811140157209589844397921 : Int) ∧ q11EdgeS000G005082P03LogArgument.den = (381483303576930848053822907114626562500 : Nat) := N3.canonical hInt2 (70981931536052010104966146020991662981) (-225248183517822355753075039328763520553) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1210567524912142811140157209589844397921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1210567524912142811140157209589844397921 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1210567524912142811140157209589844397921 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 381483303576930848053822907114626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (381483303576930848053822907114626562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 381483303576930848053822907114626562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (762966607153861696107645814229253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1210567524912142811140157209589844397921 : Int) * 1 * (762966607153861696107645814229253125000 : Int) = (1210567524912142811140157209589844397921 : Int) * 381483303576930848053822907114626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P03LogArgument / pow2z (1 : Int)) = N3.frac (1210567524912142811140157209589844397921) (762966607153861696107645814229253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (762966607153861696107645814229253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762966607153861696107645814229253124999 rfl
  have hInt41 : (4 : Int) * 762966607153861696107645814229253125000 < (1210567524912142811140157209589844397921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579836146120981648989888371852520693762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G005082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1210567524912142811140157209589844397921 : Int) - (Nat.log2 381483303576930848053822907114626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G005082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G005082P03LogDown_exact : rdn (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK) = q11EdgeS000G005082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogArgument = N3.frac (1210567524912142811140157209589844397921) (381483303576930848053822907114626562500) := rfl
  have hInt10 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1210567524912142811140157209589844397921 : Int) * 1 * (1525933214307723392215291628458506250000 : Int) = (1210567524912142811140157209589844397921 : Int) * 381483303576930848053822907114626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK) = N3.frac (1210567524912142811140157209589844397921) (1525933214307723392215291628458506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1525933214307723392215291628458506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872274787237 : Int) * 1525933214307723392215291628458506250000 ≤ (1210567524912142811140157209589844397921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772627474449392685121017775088649003696 rfl
  have hInt18 : (1210567524912142811140157209589844397921 : Int) * 1099511627776 < ((872274787237 : Int)+1) * 1525933214307723392215291628458506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753305739858330707094273853369857246303 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK)) = N3.frac (872274787237) 1099511627776 := root129_rdn_cert (872274787237 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P03LogDown = N3.frac (872274787237) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872274787237 : Int) * 1099511627776 = (872274787237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK)) = q11EdgeS000G005082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P03LogUp_exact : rup (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK) = q11EdgeS000G005082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogArgument = N3.frac (1210567524912142811140157209589844397921) (381483303576930848053822907114626562500) := rfl
  have hInt10 : (381483303576930848053822907114626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1210567524912142811140157209589844397921 : Int) * 1 * (1525933214307723392215291628458506250000 : Int) = (1210567524912142811140157209589844397921 : Int) * 381483303576930848053822907114626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK) = N3.frac (1210567524912142811140157209589844397921) (1525933214307723392215291628458506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1525933214307723392215291628458506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872274787238 : Int)-1) * 1525933214307723392215291628458506250000 < (1210567524912142811140157209589844397921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772627474449392685121017775088649003695 rfl
  have hInt18 : (1210567524912142811140157209589844397921 : Int) * 1099511627776 ≤ (872274787238 : Int) * 1525933214307723392215291628458506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753305739858330707094273853369857246304 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK)) = N3.frac (872274787238) 1099511627776 := root129_rup_cert (872274787238 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P03LogUp = N3.frac (436137393619) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872274787238 : Int) * 549755813888 = (436137393619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P03LogArgument / pow2z q11EdgeS000G005082P03LogK)) = q11EdgeS000G005082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P03LogY_exact : logCoordinate q11EdgeS000G005082P03LogDown = q11EdgeS000G005082P03LogY := by
  have hBridge1 : q11EdgeS000G005082P03LogDown = N3.frac (872274787237) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872274787237 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227236840539 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P03LogDown - (1 : Rat)) = N3.frac (-227236840539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872274787237 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971786415013 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P03LogDown + (1 : Rat)) = N3.frac (1971786415013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227236840539 : Int) * 1099511627776 * (1971786415013 : Int) = (-227236840539 : Int) * 1099511627776 * (1971786415013 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P03LogDown - (1 : Rat)) / (q11EdgeS000G005082P03LogDown + (1 : Rat))) = N3.frac (-227236840539) (1971786415013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P03LogDown = ((q11EdgeS000G005082P03LogDown - (1 : Rat)) / (q11EdgeS000G005082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P03LogDown = N3.frac (-227236840539) (1971786415013) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt23 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227236840539 : Int) * 1971786415013 = (-227236840539 : Int) * 1971786415013 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P03LogDown = q11EdgeS000G005082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P03LogH0 : Rat := ((343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948 : Rat) / 342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865)
def q11EdgeS000G005082P03LogH1 : Rat := ((88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369 : Rat) / 263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755)
def q11EdgeS000G005082P03LogH2 : Rat := ((4568704938638831454608600676344298201259701207768767541427248258030967369568 : Rat) / 22626633916713424443241736696799805949821618232576105747673760969469647771465)
def q11EdgeS000G005082P03LogH3 : Rat := ((168013272256181440192385400503317051631355282656455 : Rat) / 1163938960920202805949402932077058122579667708739197)
def q11EdgeS000G005082P03LogH4 : Rat := ((43232087566011327613986548 : Rat) / 384906224976552048507226731)
def q11EdgeS000G005082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P03LogP1 : Rat := ((51636581698146913810521 : Rat) / 3887941666429818671790169)
def q11EdgeS000G005082P03LogP2 : Rat := ((2666336569469400817163085800557037800290291441 : Rat) / 15116090401561075401940297819182573020515165048561)
def q11EdgeS000G005082P03LogP3 : Rat := ((137680506104163489472101881235407316435622544357071529333558942050761 : Rat) / 58770477705749154398030484926752742726809398006691183760191586933687396809)
def q11EdgeS000G005082P03LogP4 : Rat := ((7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481 : Rat) / 228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721)
def q11EdgeS000G005082P03LogP5 : Rat := ((367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601 : Rat) / 888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849)
def q11EdgeS000G005082P03LogP6 : Rat := ((18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121 : Rat) / 3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481)
theorem q11EdgeS000G005082P03LogH6_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 6 0 = q11EdgeS000G005082P03LogH6 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P03LogH5_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 5 1 = q11EdgeS000G005082P03LogH5 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51636581698146913810521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887941666429818671790169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH6)) = q11EdgeS000G005082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 5 0 q11EdgeS000G005082P03LogH6 q11EdgeS000G005082P03LogH5 q11EdgeS000G005082P03LogH6_exact hBridge32
theorem q11EdgeS000G005082P03LogH4_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 4 2 = q11EdgeS000G005082P03LogH4 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH4 = N3.frac (43232087566011327613986548) (384906224976552048507226731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42767358330728005389691859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51636581698146913810521 : Int) * (1 : Int) * (42767358330728005389691859 : Int) = (51636581698146913810521 : Int) * 3887941666429818671790169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH5) = N3.frac (51636581698146913810521) (42767358330728005389691859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42767358330728005389691859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384906224976552048507226731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42767358330728005389691859 + (51636581698146913810521 : Int) * 9) * (384906224976552048507226731 : Int) = (43232087566011327613986548 : Int) * 9 * 42767358330728005389691859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH5)) = N3.frac (43232087566011327613986548) (384906224976552048507226731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384906224976552048507226731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384906224976552048507226731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43232087566011327613986548 : Int) * 384906224976552048507226731 = (43232087566011327613986548 : Int) * 384906224976552048507226731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH5)) = q11EdgeS000G005082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 4 1 q11EdgeS000G005082P03LogH5 q11EdgeS000G005082P03LogH4 q11EdgeS000G005082P03LogH5_exact hBridge32
theorem q11EdgeS000G005082P03LogH3_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 3 3 = q11EdgeS000G005082P03LogH3 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH3 = N3.frac (168013272256181440192385400503317051631355282656455) (1163938960920202805949402932077058122579667708739197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P03LogH4 = N3.frac (43232087566011327613986548) (384906224976552048507226731) := rfl
  have hInt19 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384906224976552048507226731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166276994417171829421343276011008303225666815534171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51636581698146913810521 : Int) * (43232087566011327613986548 : Int) * (166276994417171829421343276011008303225666815534171 : Int) = (248039691287087253006017784615535486526923874612 : Int) * 3887941666429818671790169 * 384906224976552048507226731 := rfl
  have hBridge23 : ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH4) = N3.frac (248039691287087253006017784615535486526923874612) (166276994417171829421343276011008303225666815534171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166276994417171829421343276011008303225666815534171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163938960920202805949402932077058122579667708739197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166276994417171829421343276011008303225666815534171 + (248039691287087253006017784615535486526923874612 : Int) * 7) * (1163938960920202805949402932077058122579667708739197 : Int) = (168013272256181440192385400503317051631355282656455 : Int) * 7 * 166276994417171829421343276011008303225666815534171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH4)) = N3.frac (168013272256181440192385400503317051631355282656455) (1163938960920202805949402932077058122579667708739197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163938960920202805949402932077058122579667708739197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163938960920202805949402932077058122579667708739197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168013272256181440192385400503317051631355282656455 : Int) * 1163938960920202805949402932077058122579667708739197 = (168013272256181440192385400503317051631355282656455 : Int) * 1163938960920202805949402932077058122579667708739197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH4)) = q11EdgeS000G005082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 3 2 q11EdgeS000G005082P03LogH4 q11EdgeS000G005082P03LogH3 q11EdgeS000G005082P03LogH4_exact hBridge32
theorem q11EdgeS000G005082P03LogH2_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 2 4 = q11EdgeS000G005082P03LogH2 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH2 = N3.frac (4568704938638831454608600676344298201259701207768767541427248258030967369568) (22626633916713424443241736696799805949821618232576105747673760969469647771465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P03LogH3 = N3.frac (168013272256181440192385400503317051631355282656455) (1163938960920202805949402932077058122579667708739197) := rfl
  have hInt19 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163938960920202805949402932077058122579667708739197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4525326783342684888648347339359961189964323646515221149534752193893929554293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51636581698146913810521 : Int) * (168013272256181440192385400503317051631355282656455 : Int) * (4525326783342684888648347339359961189964323646515221149534752193893929554293 : Int) = (8675631059229313192050667396867402259075512250709278378499212827407563055 : Int) * 3887941666429818671790169 * 1163938960920202805949402932077058122579667708739197 := rfl
  have hBridge23 : ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH3) = N3.frac (8675631059229313192050667396867402259075512250709278378499212827407563055) (4525326783342684888648347339359961189964323646515221149534752193893929554293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4525326783342684888648347339359961189964323646515221149534752193893929554293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22626633916713424443241736696799805949821618232576105747673760969469647771465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4525326783342684888648347339359961189964323646515221149534752193893929554293 + (8675631059229313192050667396867402259075512250709278378499212827407563055 : Int) * 5) * (22626633916713424443241736696799805949821618232576105747673760969469647771465 : Int) = (4568704938638831454608600676344298201259701207768767541427248258030967369568 : Int) * 5 * 4525326783342684888648347339359961189964323646515221149534752193893929554293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH3)) = N3.frac (4568704938638831454608600676344298201259701207768767541427248258030967369568) (22626633916713424443241736696799805949821618232576105747673760969469647771465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22626633916713424443241736696799805949821618232576105747673760969469647771465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22626633916713424443241736696799805949821618232576105747673760969469647771465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4568704938638831454608600676344298201259701207768767541427248258030967369568 : Int) * 22626633916713424443241736696799805949821618232576105747673760969469647771465 = (4568704938638831454608600676344298201259701207768767541427248258030967369568 : Int) * 22626633916713424443241736696799805949821618232576105747673760969469647771465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH3)) = q11EdgeS000G005082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 2 3 q11EdgeS000G005082P03LogH3 q11EdgeS000G005082P03LogH2 q11EdgeS000G005082P03LogH3_exact hBridge32
theorem q11EdgeS000G005082P03LogH1_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 1 5 = q11EdgeS000G005082P03LogH1 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH1 = N3.frac (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369) (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P03LogH2 = N3.frac (4568704938638831454608600676344298201259701207768767541427248258030967369568) (22626633916713424443241736696799805949821618232576105747673760969469647771465) := rfl
  have hInt19 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22626633916713424443241736696799805949821618232576105747673760969469647771465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87971032775844246411586553691077782490668477184361746555762726784162623677025562972144060132945727585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51636581698146913810521 : Int) * (4568704938638831454608600676344298201259701207768767541427248258030967369568 : Int) * (87971032775844246411586553691077782490668477184361746555762726784162623677025562972144060132945727585 : Int) = (235912305818751303172830729653485632817802406602919826312429919766907168961156979823147046933624928 : Int) * 3887941666429818671790169 * 22626633916713424443241736696799805949821618232576105747673760969469647771465 := rfl
  have hBridge23 : ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH2) = N3.frac (235912305818751303172830729653485632817802406602919826312429919766907168961156979823147046933624928) (87971032775844246411586553691077782490668477184361746555762726784162623677025562972144060132945727585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87971032775844246411586553691077782490668477184361746555762726784162623677025562972144060132945727585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87971032775844246411586553691077782490668477184361746555762726784162623677025562972144060132945727585 + (235912305818751303172830729653485632817802406602919826312429919766907168961156979823147046933624928 : Int) * 3) * (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 : Int) = (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369 : Int) * 3 * 87971032775844246411586553691077782490668477184361746555762726784162623677025562972144060132945727585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH2)) = N3.frac (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369) (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369 : Int) * 263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 = (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369 : Int) * 263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH2)) = q11EdgeS000G005082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 1 4 q11EdgeS000G005082P03LogH2 q11EdgeS000G005082P03LogH1 q11EdgeS000G005082P03LogH2_exact hBridge32
theorem q11EdgeS000G005082P03LogH0_exact : hsum (q11EdgeS000G005082P03LogY ^ 2) 0 6 = q11EdgeS000G005082P03LogH0 := by
  have hBridge1 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt2 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge6 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge8 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P03LogH0 = N3.frac (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948) (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P03LogH1 = N3.frac (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369) (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755) := rfl
  have hInt19 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51636581698146913810521 : Int) * (88678769693300500321105045880038239389121884404170506034700016543463345183909033911613501273746602369 : Int) * (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) = (1526356178719755274687657627403974060649410248704503426032239399291418398912945201277580233075944815054768481018068931908083 : Int) * 3887941666429818671790169 * 263913098327532739234759661073233347472005431553085239667288180352487871031076688916432180398837182755 := rfl
  have hBridge23 : ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH1) = N3.frac (1526356178719755274687657627403974060649410248704503426032239399291418398912945201277580233075944815054768481018068931908083) (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 + (1526356178719755274687657627403974060649410248704503426032239399291418398912945201277580233075944815054768481018068931908083 : Int) * 1) * (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) = (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948 : Int) * 1 * 342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH1)) = N3.frac (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948) (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948 : Int) * 342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 = (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948 : Int) * 342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P03LogY ^ 2) * q11EdgeS000G005082P03LogH1)) = q11EdgeS000G005082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 0 5 q11EdgeS000G005082P03LogH1 q11EdgeS000G005082P03LogH0 q11EdgeS000G005082P03LogH1_exact hBridge32
theorem q11EdgeS000G005082P03LogP0_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P03LogP0 := by
  have hBridge1 : q11EdgeS000G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P03LogP1_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P03LogP1 := by
  have hBridge1 : q11EdgeS000G005082P03LogP1 = N3.frac (51636581698146913810521) (3887941666429818671790169) := rfl
  have hBridge2 : q11EdgeS000G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt4 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge8 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge10 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51636581698146913810521 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1 * 3887941666429818671790169 := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogP0 * (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51636581698146913810521 : Int) * 3887941666429818671790169 = (51636581698146913810521 : Int) * 3887941666429818671790169 := rfl
  have hBridge19 : (q11EdgeS000G005082P03LogP0 * (q11EdgeS000G005082P03LogY ^ 2)) = q11EdgeS000G005082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 0 q11EdgeS000G005082P03LogP0 q11EdgeS000G005082P03LogP1 q11EdgeS000G005082P03LogP0_exact hBridge19
theorem q11EdgeS000G005082P03LogP2_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P03LogP2 := by
  have hBridge1 : q11EdgeS000G005082P03LogP2 = N3.frac (2666336569469400817163085800557037800290291441) (15116090401561075401940297819182573020515165048561) := rfl
  have hBridge2 : q11EdgeS000G005082P03LogP1 = N3.frac (51636581698146913810521) (3887941666429818671790169) := rfl
  have hBridge3 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt4 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge8 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge10 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge9.trans hBridge8
  have hInt11 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15116090401561075401940297819182573020515165048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51636581698146913810521 : Int) * (51636581698146913810521 : Int) * (15116090401561075401940297819182573020515165048561 : Int) = (2666336569469400817163085800557037800290291441 : Int) * 3887941666429818671790169 * 3887941666429818671790169 := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogP1 * (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (2666336569469400817163085800557037800290291441) (15116090401561075401940297819182573020515165048561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15116090401561075401940297819182573020515165048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15116090401561075401940297819182573020515165048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2666336569469400817163085800557037800290291441 : Int) * 15116090401561075401940297819182573020515165048561 = (2666336569469400817163085800557037800290291441 : Int) * 15116090401561075401940297819182573020515165048561 := rfl
  have hBridge19 : (q11EdgeS000G005082P03LogP1 * (q11EdgeS000G005082P03LogY ^ 2)) = q11EdgeS000G005082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 1 q11EdgeS000G005082P03LogP1 q11EdgeS000G005082P03LogP2 q11EdgeS000G005082P03LogP1_exact hBridge19
theorem q11EdgeS000G005082P03LogP3_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P03LogP3 := by
  have hBridge1 : q11EdgeS000G005082P03LogP3 = N3.frac (137680506104163489472101881235407316435622544357071529333558942050761) (58770477705749154398030484926752742726809398006691183760191586933687396809) := rfl
  have hBridge2 : q11EdgeS000G005082P03LogP2 = N3.frac (2666336569469400817163085800557037800290291441) (15116090401561075401940297819182573020515165048561) := rfl
  have hBridge3 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt4 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge8 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge10 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge9.trans hBridge8
  have hInt11 : (15116090401561075401940297819182573020515165048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770477705749154398030484926752742726809398006691183760191586933687396809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2666336569469400817163085800557037800290291441 : Int) * (51636581698146913810521 : Int) * (58770477705749154398030484926752742726809398006691183760191586933687396809 : Int) = (137680506104163489472101881235407316435622544357071529333558942050761 : Int) * 15116090401561075401940297819182573020515165048561 * 3887941666429818671790169 := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogP2 * (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (137680506104163489472101881235407316435622544357071529333558942050761) (58770477705749154398030484926752742726809398006691183760191586933687396809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58770477705749154398030484926752742726809398006691183760191586933687396809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58770477705749154398030484926752742726809398006691183760191586933687396809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137680506104163489472101881235407316435622544357071529333558942050761 : Int) * 58770477705749154398030484926752742726809398006691183760191586933687396809 = (137680506104163489472101881235407316435622544357071529333558942050761 : Int) * 58770477705749154398030484926752742726809398006691183760191586933687396809 := rfl
  have hBridge19 : (q11EdgeS000G005082P03LogP2 * (q11EdgeS000G005082P03LogY ^ 2)) = q11EdgeS000G005082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 2 q11EdgeS000G005082P03LogP2 q11EdgeS000G005082P03LogP3 q11EdgeS000G005082P03LogP2_exact hBridge19
theorem q11EdgeS000G005082P03LogP4_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P03LogP4 := by
  have hBridge1 : q11EdgeS000G005082P03LogP4 = N3.frac (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481) (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721) := rfl
  have hBridge2 : q11EdgeS000G005082P03LogP3 = N3.frac (137680506104163489472101881235407316435622544357071529333558942050761) (58770477705749154398030484926752742726809398006691183760191586933687396809) := rfl
  have hBridge3 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt4 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge8 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge10 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge9.trans hBridge8
  have hInt11 : (58770477705749154398030484926752742726809398006691183760191586933687396809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137680506104163489472101881235407316435622544357071529333558942050761 : Int) * (51636581698146913810521 : Int) * (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 : Int) = (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481 : Int) * 58770477705749154398030484926752742726809398006691183760191586933687396809 * 3887941666429818671790169 := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogP3 * (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481) (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481 : Int) * 228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 = (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481 : Int) * 228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 := rfl
  have hBridge19 : (q11EdgeS000G005082P03LogP3 * (q11EdgeS000G005082P03LogY ^ 2)) = q11EdgeS000G005082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 3 q11EdgeS000G005082P03LogP3 q11EdgeS000G005082P03LogP4 q11EdgeS000G005082P03LogP3_exact hBridge19
theorem q11EdgeS000G005082P03LogP5_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P03LogP5 := by
  have hBridge1 : q11EdgeS000G005082P03LogP5 = N3.frac (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601) (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849) := rfl
  have hBridge2 : q11EdgeS000G005082P03LogP4 = N3.frac (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481) (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721) := rfl
  have hBridge3 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt4 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge8 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge10 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge9.trans hBridge8
  have hInt11 : (228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7109350701689852889861174140973113619530387945067633048038470528729522211391208720717856481 : Int) * (51636581698146913810521 : Int) * (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 : Int) = (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601 : Int) * 228496189028166873796328710885916318157580460219121419625357731906915905654611851875698857488170721 * 3887941666429818671790169 := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogP4 * (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601) (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601 : Int) * 888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 = (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601 : Int) * 888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 := rfl
  have hBridge19 : (q11EdgeS000G005082P03LogP4 * (q11EdgeS000G005082P03LogY ^ 2)) = q11EdgeS000G005082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 4 q11EdgeS000G005082P03LogP4 q11EdgeS000G005082P03LogP5 q11EdgeS000G005082P03LogP4_exact hBridge19
theorem q11EdgeS000G005082P03LogP6_exact : (q11EdgeS000G005082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P03LogP6 := by
  have hBridge1 : q11EdgeS000G005082P03LogP6 = N3.frac (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121) (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481) := rfl
  have hBridge2 : q11EdgeS000G005082P03LogP5 = N3.frac (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601) (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849) := rfl
  have hBridge3 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hInt4 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge8 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge10 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge9.trans hBridge8
  have hInt11 : (888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367102568328586177206833315850532579456058874475974261920086530901856711362984187059340850334395990712150905836601 : Int) * (51636581698146913810521 : Int) * (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 : Int) = (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121 : Int) * 888379853943033964710912065334982147647068470673095670463706768078043514404444607905332326346115780803714214043902161441849 * 3887941666429818671790169 := rfl
  have hBridge15 : (q11EdgeS000G005082P03LogP5 * (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121) (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121 : Int) * 3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 = (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121 : Int) * 3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 := rfl
  have hBridge19 : (q11EdgeS000G005082P03LogP5 * (q11EdgeS000G005082P03LogY ^ 2)) = q11EdgeS000G005082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03LogY ^ 2) 5 q11EdgeS000G005082P03LogP5 q11EdgeS000G005082P03LogP6 q11EdgeS000G005082P03LogP5_exact hBridge19
def q11EdgeS000G005082P03LogPositive : QI := ⟨((634845629481 : Rat) / 549755813888), ((1269691258967 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P03LogPositive_exact : logPos q11EdgeS000G005082P03LogArgument q11EdgeS000G005082P03LogK = q11EdgeS000G005082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P03LogArgument q11EdgeS000G005082P03LogK q11EdgeS000G005082P03LogDown q11EdgeS000G005082P03LogUp q11EdgeS000G005082P03LogY q11EdgeS000G005082P03LogH0 q11EdgeS000G005082P03LogP6 q11EdgeS000G005082P03LogPositive
    q11EdgeS000G005082P03LogDown_exact q11EdgeS000G005082P03LogUp_exact q11EdgeS000G005082P03LogY_exact q11EdgeS000G005082P03LogH0_exact q11EdgeS000G005082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03LogDown = N3.frac (872274787237) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P03LogUp = N3.frac (436137393619) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082P03LogY = N3.frac (-227236840539) (1971786415013) := rfl
  have hBridge7 : q11EdgeS000G005082P03LogH0 = N3.frac (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948) (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865) := rfl
  have hBridge8 : q11EdgeS000G005082P03LogP6 = N3.frac (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121) (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872274787237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872274787236 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971786415013 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971786415012 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227236840539 : Int) * 1 < (0 : Int) * 1971786415013 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227236840538 rfl
  have hBridge16 : q11EdgeS000G005082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G005082P03LogY) = N3.frac (227236840539) (1971786415013) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227236840539) (1971786415013))
  have hInt18 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227236840539 : Int) * (343552599946787831688388802781372100904770771457846336554559345109338171444624119244830525876330520424484740887920401087019948 : Int) * (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) = (-78067807370867086394639977515463771772920813418114640540013728578022947584387894253630875308639231704157521656387101453136074186388071972 : Int) * 1971786415013 * 342026243768068076413701145153968126844121361209141833128527105710046753045711174043552945643254575609429972406902332155111865 := rfl
  have hBridge22 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0) = N3.frac (-78067807370867086394639977515463771772920813418114640540013728578022947584387894253630875308639231704157521656387101453136074186388071972) (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78067807370867086394639977515463771772920813418114640540013728578022947584387894253630875308639231704157521656387101453136074186388071972 : Int) * (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) = (-156135614741734172789279955030927543545841626836229281080027457156045895168775788507261750617278463408315043312774202906272148372776143944 : Int) * 1 * 674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) = N3.frac (-156135614741734172789279955030927543545841626836229281080027457156045895168775788507261750617278463408315043312774202906272148372776143944) (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6810489250195990136263208604755981745814871353846379621509638454165379269269682794473367984982701677899883441943655210498413088021723760355514263966956099587253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227236840539 : Int) * (18955921761098599885339352323090248334684755762311716724511982306025726114429177496312041838831584415760811922604819589160934912300679121 : Int) * (6810489250195990136263208604755981745814871353846379621509638454165379269269682794473367984982701677899883441943655210498413088021723760355514263966956099587253 : Int) = (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * 1971786415013 * 3453969049761958390719667852908209667185005242148893978134899987354677849037757967531121838774204707154257770231493282443272982662253107967023382481 := rfl
  have hBridge32 : ((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) = N3.frac (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219) (6810489250195990136263208604755981745814871353846379621509638454165379269269682794473367984982701677899883441943655210498413088021723760355514263966956099587253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971786415013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227236840539 : Int) * (-227236840539 : Int) * (3887941666429818671790169 : Int) = (51636581698146913810521 : Int) * 1971786415013 * 1971786415013 := rfl
  have hBridge37 : (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) = N3.frac (51636581698146913810521) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G005082P03LogY ^ 2) = (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogY) := pow_two q11EdgeS000G005082P03LogY
  have hBridge39 : (q11EdgeS000G005082P03LogY ^ 2) = N3.frac (51636581698146913810521) (3887941666429818671790169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887941666429818671790169 - (51636581698146913810521 : Int) * 1) * (3887941666429818671790169 : Int) = (3836305084731671757979648 : Int) * 1 * 3887941666429818671790169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2)) = N3.frac (3836305084731671757979648) (3887941666429818671790169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6810489250195990136263208604755981745814871353846379621509638454165379269269682794473367984982701677899883441943655210498413088021723760355514263966956099587253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887941666429818671790169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6720037691313671557461191288213682276920705029353771920337553574434815087027088696853746232018845474411733786334524139044268937196313265004034118024764877438976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836305084731671757979648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * 3887941666429818671790169 * (6720037691313671557461191288213682276920705029353771920337553574434815087027088696853746232018845474411733786334524139044268937196313265004034118024764877438976 : Int) = (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * 6810489250195990136263208604755981745814871353846379621509638454165379269269682794473367984982701677899883441943655210498413088021723760355514263966956099587253 * (3836305084731671757979648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))) = N3.frac (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219) (6720037691313671557461191288213682276920705029353771920337553574434815087027088696853746232018845474411733786334524139044268937196313265004034118024764877438976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6720037691313671557461191288213682276920705029353771920337553574434815087027088696853746232018845474411733786334524139044268937196313265004034118024764877438976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * (3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 : Int) = (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * 1 * 6720037691313671557461191288213682276920705029353771920337553574434815087027088696853746232018845474411733786334524139044268937196313265004034118024764877438976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2)))) = N3.frac (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219) (3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G005082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G005082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G005082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G005082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((436137393619 : Int) * 1099511627776 - (872274787237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G005082P03LogUp - q11EdgeS000G005082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872274787237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872274787237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872274787237 : Int) = (1 : Int) * 1099511627776 * (872274787237 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G005082P03LogUp - q11EdgeS000G005082P03LogDown) / q11EdgeS000G005082P03LogDown) = N3.frac (1) (872274787237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-156135614741734172789279955030927543545841626836229281080027457156045895168775788507261750617278463408315043312774202906272148372776143944 : Int) * 3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 - (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * 674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245) * (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 : Int) = (-42784560910338352590903511480373996708224176074174784410109218973967941130115564882978511754646681512700304934257392999247004921635992166919713156284689850631453 : Int) * 674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 * 3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) = N3.frac (-42784560910338352590903511480373996708224176074174784410109218973967941130115564882978511754646681512700304934257392999247004921635992166919713156284689850631453) (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G005082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17624000216591450484293247263515115987331332045290825634887955026336423386883253017757227075626206450111644661350194342014064385690556982766240906303504384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42784560910338352590903511480373996708224176074174784410109218973967941130115564882978511754646681512700304934257392999247004921635992166919713156284689850631453 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840) * (17624000216591450484293247263515115987331332045290825634887955026336423386883253017757227075626206450111644661350194342014064385690556982766240906303504384000000000000000000000 : Int) = (20351798432745609378931977797195435715668189493347881054097681015011301271368439149096980117344977069122334525266872177822775818260586443271661171765348361067255940052574390131 : Int) * 184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogK : Rat) * L2.lo)) = N3.frac (20351798432745609378931977797195435715668189493347881054097681015011301271368439149096980117344977069122334525266872177822775818260586443271661171765348361067255940052574390131) (17624000216591450484293247263515115987331332045290825634887955026336423386883253017757227075626206450111644661350194342014064385690556982766240906303504384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-156135614741734172789279955030927543545841626836229281080027457156045895168775788507261750617278463408315043312774202906272148372776143944 : Int) * 3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 + (4307483770496522595601022087743597968534670147994588959339268715869157423896231073738386711916069085960957097222121398495026859474627371040083686219 : Int) * 674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245) * (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 : Int) = (-42784560909864529376148893994857884278572380297635970693829814188440621571369957566349926336535458974389537334801687718552571567801539212377504145470280645147363 : Int) * 674402701039801385036702722877915550741236908292467418066745539829009969044623774782372561815168996866626674968677460416556978530330429245 * 3360018845656835778730595644106841138460352514676885960168776787217407543513544348426873116009422737205866893167262069522134468598156632502017059012382438719488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) = N3.frac (-42784560909864529376148893994857884278572380297635970693829814188440621571369957566349926336535458974389537334801687718552571567801539212377504145470280645147363) (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872274787237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26400148073017995404311822917982323230759912615318389687040389042422487841892134166211145911502607220903239874885630546245342253271230683944419749383004875653120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42784560909864529376148893994857884278572380297635970693829814188440621571369957566349926336535458974389537334801687718552571567801539212377504145470280645147363 : Int) * 872274787237 + (1 : Int) * 184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840) * (26400148073017995404311822917982323230759912615318389687040389042422487841892134166211145911502607220903239874885630546245342253271230683944419749383004875653120 : Int) = (-6112080129950381192037727586668455127945633578743205571918369354123435273480925260834855368150270625909008368441328705141595406489341096850446065906108878094149 : Int) * 184801036511125967830182760425876262615319388307228727809282723296957414893244939163478021380518250546322679124199413823717395772898614787610938245681034129571840 * 872274787237 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogUp - q11EdgeS000G005082P03LogDown) / q11EdgeS000G005082P03LogDown)) = N3.frac (-6112080129950381192037727586668455127945633578743205571918369354123435273480925260834855368150270625909008368441328705141595406489341096850446065906108878094149) (26400148073017995404311822917982323230759912615318389687040389042422487841892134166211145911502607220903239874885630546245342253271230683944419749383004875653120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G005082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26400148073017995404311822917982323230759912615318389687040389042422487841892134166211145911502607220903239874885630546245342253271230683944419749383004875653120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2517714316655921497756178180502159426761618863612975090698279289476631912411893288251032439375172350015949237335742048859152055098650997538034415186214912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6112080129950381192037727586668455127945633578743205571918369354123435273480925260834855368150270625909008368441328705141595406489341096850446065906108878094149 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26400148073017995404311822917982323230759912615318389687040389042422487841892134166211145911502607220903239874885630546245342253271230683944419749383004875653120) * (2517714316655921497756178180502159426761618863612975090698279289476631912411893288251032439375172350015949237335742048859152055098650997538034415186214912000000000000000000000 : Int) = (2907399776115857332069380568823638299644878676354429724199112101305324746412985365673659041849307247733857466419648935749536680474187717710417057240866854042219727685888079307 : Int) * 26400148073017995404311822917982323230759912615318389687040389042422487841892134166211145911502607220903239874885630546245342253271230683944419749383004875653120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogUp - q11EdgeS000G005082P03LogDown) / q11EdgeS000G005082P03LogDown)) + ((q11EdgeS000G005082P03LogK : Rat) * L2.hi)) = N3.frac (2907399776115857332069380568823638299644878676354429724199112101305324746412985365673659041849307247733857466419648935749536680474187717710417057240866854042219727685888079307) (2517714316655921497756178180502159426761618863612975090698279289476631912411893288251032439375172350015949237335742048859152055098650997538034415186214912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17624000216591450484293247263515115987331332045290825634887955026336423386883253017757227075626206450111644661350194342014064385690556982766240906303504384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269691258962 : Int) * 17624000216591450484293247263515115987331332045290825634887955026336423386883253017757227075626206450111644661350194342014064385690556982766240906303504384000000000000000000000 ≤ (20351798432745609378931977797195435715668189493347881054097681015011301271368439149096980117344977069122334525266872177822775818260586443271661171765348361067255940052574390131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6611183338573583365775343859725910119986617842061400523158475270193310425865581981931576445712746027268432170839747004457311982513904262573344995306073852811142712266279878656 rfl
  have hInt115 : (20351798432745609378931977797195435715668189493347881054097681015011301271368439149096980117344977069122334525266872177822775818260586443271661171765348361067255940052574390131 : Int) * 1099511627776 < ((1269691258962 : Int)+1) * 17624000216591450484293247263515115987331332045290825634887955026336423386883253017757227075626206450111644661350194342014064385690556982766240906303504384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11012816878017867118517903403789205867344714203229425111729479756143112961017671035825650629913460422843212490510447337556752403176652720192895910997430531188857287733720121343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogK : Rat) * L2.lo))) = N3.frac (1269691258962) 1099511627776 := root129_rdn_cert (1269691258962 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2517714316655921497756178180502159426761618863612975090698279289476631912411893288251032439375172350015949237335742048859152055098650997538034415186214912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269691258967 : Int)-1) * 2517714316655921497756178180502159426761618863612975090698279289476631912411893288251032439375172350015949237335742048859152055098650997538034415186214912000000000000000000000 < (2907399776115857332069380568823638299644878676354429724199112101305324746412985365673659041849307247733857466419648935749536680474187717710417057240866854042219727685888079307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144912424482977688897347662592668871478717280868217334648698197206925844412533710183665758824712798273606410638057336561348658848359311920521051722317224170255702993752031231 rfl
  have hInt119 : (2907399776115857332069380568823638299644878676354429724199112101305324746412985365673659041849307247733857466419648935749536680474187717710417057240866854042219727685888079307 : Int) * 1099511627776 ≤ (1269691258967 : Int) * 2517714316655921497756178180502159426761618863612975090698279289476631912411893288251032439375172350015949237335742048859152055098650997538034415186214912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1372801892172943808858830517909490555282901582744757756049581092269706067999359578067366680550459551742342826697684712297803396250291685617513363463897687829744297006247968768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogUp - q11EdgeS000G005082P03LogDown) / q11EdgeS000G005082P03LogDown)) + ((q11EdgeS000G005082P03LogK : Rat) * L2.hi))) = N3.frac (1269691258967) 1099511627776 := root129_rup_cert (1269691258967 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G005082P03LogPositive.lo = N3.frac (634845629481) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G005082P03LogPositive.hi = N3.frac (1269691258967) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269691258962 : Int) * 549755813888 = (634845629481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogK : Rat) * L2.lo))) = q11EdgeS000G005082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269691258967 : Int) * 1099511627776 = (1269691258967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G005082P03LogY * q11EdgeS000G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G005082P03LogY) * q11EdgeS000G005082P03LogP6) / ((1 : Rat) - (q11EdgeS000G005082P03LogY ^ 2))))) + ((q11EdgeS000G005082P03LogUp - q11EdgeS000G005082P03LogDown) / q11EdgeS000G005082P03LogDown)) + ((q11EdgeS000G005082P03LogK : Rat) * L2.hi))) = q11EdgeS000G005082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G005082P03LogValue : QI := ⟨((634845629481 : Rat) / 549755813888), ((1269691258967 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P03LogValue_exact : logI q11EdgeS000G005082P03LogArgument = q11EdgeS000G005082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P03LogArgument q11EdgeS000G005082P03LogK q11EdgeS000G005082P03LogPositive q11EdgeS000G005082P03LogValue q11EdgeS000G005082P03LogK_exact q11EdgeS000G005082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03LogArgument = N3.frac (1210567524912142811140157209589844397921) (381483303576930848053822907114626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (381483303576930848053822907114626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381483303576930848053822907114626562499 rfl
  have hInt7 : (0 : Int) * 381483303576930848053822907114626562500 < (1210567524912142811140157209589844397921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210567524912142811140157209589844397920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P03LogPositive.lo = N3.frac (634845629481) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082P03LogPositive.hi = N3.frac (1269691258967) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082P03LogValue.lo = N3.frac (634845629481) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082P03LogValue.hi = N3.frac (1269691258967) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634845629481 : Int) * 549755813888 = (634845629481 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082P03LogPositive.lo = q11EdgeS000G005082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269691258967 : Int) * 1099511627776 = (1269691258967 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082P03LogPositive.hi = q11EdgeS000G005082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P03AtanMagnitude : Rat := ((34792699314916744911 : Rat) / 188677751562500000)
def q11EdgeS000G005082P03AtanReduced : Rat := ((188677751562500000 : Rat) / 34792699314916744911)
def q11EdgeS000G005082P03AtanRatio : Rat := ((188677751562500000 : Rat) / 34792699314916744911)
def q11EdgeS000G005082P03AtanDown : Rat := ((1490638739 : Rat) / 274877906944)
def q11EdgeS000G005082P03AtanUp : Rat := ((5962554957 : Rat) / 1099511627776)
def q11EdgeS000G005082P03AtanIndex : Nat := 0
theorem q11EdgeS000G005082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P03AtanArgument = q11EdgeS000G005082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P03AtanArgument = N3.frac (34792699314916744911) (188677751562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (188677751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188677751562499999 rfl
  have hInt5 : (0 : Int) * 188677751562500000 ≤ (34792699314916744911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34792699314916744911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P03AtanMagnitude = N3.frac (34792699314916744911) (188677751562500000) := rfl
  have hInt8 : (188677751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (188677751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34792699314916744911 : Int) * 188677751562500000 = (34792699314916744911 : Int) * 188677751562500000 := rfl
  have hBridge11 : q11EdgeS000G005082P03AtanArgument = q11EdgeS000G005082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P03AtanMagnitude = q11EdgeS000G005082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P03AtanMagnitude = N3.frac (34792699314916744911) (188677751562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (188677751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188677751562499999 rfl
  have hInt5 : (1 : Int) * 188677751562500000 < (34792699314916744911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34604021563354244910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (188677751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 188677751562500000 * (34792699314916744911 : Int) = (188677751562500000 : Int) * 1 * (34792699314916744911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P03AtanMagnitude) = N3.frac (188677751562500000) (34792699314916744911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P03AtanReduced = N3.frac (188677751562500000) (34792699314916744911) := rfl
  have hInt14 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (188677751562500000 : Int) * 34792699314916744911 = (188677751562500000 : Int) * 34792699314916744911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P03AtanMagnitude) = q11EdgeS000G005082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P03AtanIndex_exact : atIdx q11EdgeS000G005082P03AtanReduced = q11EdgeS000G005082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P03AtanReduced = N3.frac (188677751562500000) (34792699314916744911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34792699314916744911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34792699314916744910 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (188677751562500000 : Int) * 8 < (1 : Int) * 34792699314916744911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33283277302416744910 rfl
  have hBridge13 : q11EdgeS000G005082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P03AtanIndex]
theorem q11EdgeS000G005082P03AtanRatio_exact : (q11EdgeS000G005082P03AtanReduced - (q11EdgeS000G005082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P03AtanReduced * ((q11EdgeS000G005082P03AtanIndex : Rat) / 4)) = q11EdgeS000G005082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P03AtanReduced = N3.frac (188677751562500000) (34792699314916744911) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((188677751562500000 : Int) * 1 - (0 : Int) * 34792699314916744911) * (34792699314916744911 : Int) = (188677751562500000 : Int) * 34792699314916744911 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P03AtanReduced - ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (188677751562500000) (34792699314916744911) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188677751562500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34792699314916744911 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P03AtanReduced * ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P03AtanReduced * ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (188677751562500000 : Int) * 1 * (34792699314916744911 : Int) = (188677751562500000 : Int) * 34792699314916744911 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P03AtanReduced - ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P03AtanReduced * ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (188677751562500000) (34792699314916744911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P03AtanRatio = N3.frac (188677751562500000) (34792699314916744911) := rfl
  have hInt35 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34792699314916744911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (188677751562500000 : Int) * 34792699314916744911 = (188677751562500000 : Int) * 34792699314916744911 := rfl
  have hBridge38 : ((q11EdgeS000G005082P03AtanReduced - ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P03AtanReduced * ((q11EdgeS000G005082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P03AtanDown_exact : rdn q11EdgeS000G005082P03AtanRatio = q11EdgeS000G005082P03AtanDown := by
  have hBridge1 : q11EdgeS000G005082P03AtanRatio = N3.frac (188677751562500000) (34792699314916744911) := rfl
  have hInt2 : 0 < (34792699314916744911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5962554956 : Int) * 34792699314916744911 ≤ (188677751562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12825460303529171084 rfl
  have hInt4 : (188677751562500000 : Int) * 1099511627776 < ((5962554956 : Int)+1) * 34792699314916744911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21967239011387573826 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P03AtanRatio) = N3.frac (5962554956) 1099511627776 := root129_rdn_cert (5962554956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5962554956 : Int) * 274877906944 = (1490638739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P03AtanRatio) = q11EdgeS000G005082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P03AtanUp_exact : rup q11EdgeS000G005082P03AtanRatio = q11EdgeS000G005082P03AtanUp := by
  have hBridge1 : q11EdgeS000G005082P03AtanRatio = N3.frac (188677751562500000) (34792699314916744911) := rfl
  have hInt2 : 0 < (34792699314916744911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5962554957 : Int)-1) * 34792699314916744911 < (188677751562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825460303529171083 rfl
  have hInt4 : (188677751562500000 : Int) * 1099511627776 ≤ (5962554957 : Int) * 34792699314916744911 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21967239011387573827 rfl
  have hBridge5 : (rup q11EdgeS000G005082P03AtanRatio) = N3.frac (5962554957) 1099511627776 := root129_rup_cert (5962554957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P03AtanUp = N3.frac (5962554957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5962554957 : Int) * 1099511627776 = (5962554957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P03AtanRatio) = q11EdgeS000G005082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P03AtanH0 : Rat := ((8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G005082P03AtanH1 : Rat := ((37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G005082P03AtanH2 : Rat := ((298925609516248412184875492109653685954077912146412112547596519494655133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G005082P03AtanH3 : Rat := ((565177159103073425278862602350706910248095235375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G005082P03AtanH4 : Rat := ((831116502950405690019407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G005082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P03AtanP1 : Rat := ((2222003850207510121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G005082P03AtanP2 : Rat := ((4937301110336999075594992150317434641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G005082P03AtanP3 : Rat := ((10970702076802626694237978627678723462531788900763501561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G005082P03AtanP4 : Rat := ((24376942254134963920121825685358993044655991539719278889166901051306798881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G005082P03AtanP5 : Rat := ((54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G005082P03AtanP6 : Rat := ((120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G005082P03AtanH6_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 6 0 = q11EdgeS000G005082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P03AtanH5_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 5 1 = q11EdgeS000G005082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2222003850207510121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH6)) = q11EdgeS000G005082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P03AtanDown ^ 2) 5 0 q11EdgeS000G005082P03AtanH6 q11EdgeS000G005082P03AtanH5 q11EdgeS000G005082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e89508d77fd2742e : q11EdgeS000G005082P03AtanH4 = N3.frac (831116502950405690019407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanH4_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 4 2 = q11EdgeS000G005082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH4 = N3.frac (831116502950405690019407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e89508d77fd2742e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2222003850207510121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-2222003850207510121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH5) = N3.frac (-2222003850207510121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-2222003850207510121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831116502950405690019407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH5)) = N3.frac (831116502950405690019407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831116502950405690019407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831116502950405690019407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH5)) = q11EdgeS000G005082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P03AtanDown ^ 2) 4 1 q11EdgeS000G005082P03AtanH5 q11EdgeS000G005082P03AtanH4 q11EdgeS000G005082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a8e8f84f4db9cf2 : q11EdgeS000G005082P03AtanH3 = N3.frac (565177159103073425278862602350706910248095235375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanH3_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 3 3 = q11EdgeS000G005082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH3 = N3.frac (565177159103073425278862602350706910248095235375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4a8e8f84f4db9cf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P03AtanH4 = N3.frac (831116502950405690019407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e89508d77fd2742e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2222003850207510121 : Int) * (831116502950405690019407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-1846744069526802888377364470451965638918247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH4) = N3.frac (-1846744069526802888377364470451965638918247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-1846744069526802888377364470451965638918247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565177159103073425278862602350706910248095235375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH4)) = N3.frac (565177159103073425278862602350706910248095235375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565177159103073425278862602350706910248095235375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565177159103073425278862602350706910248095235375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH4)) = q11EdgeS000G005082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P03AtanDown ^ 2) 3 2 q11EdgeS000G005082P03AtanH4 q11EdgeS000G005082P03AtanH3 q11EdgeS000G005082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3c80af31932b701 : q11EdgeS000G005082P03AtanH2 = N3.frac (298925609516248412184875492109653685954077912146412112547596519494655133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanH2_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 2 4 = q11EdgeS000G005082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH2 = N3.frac (298925609516248412184875492109653685954077912146412112547596519494655133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d3c80af31932b701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P03AtanH3 = N3.frac (565177159103073425278862602350706910248095235375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4a8e8f84f4db9cf2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2222003850207510121 : Int) * (565177159103073425278862602350706910248095235375 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-1255825823576371678474235043995791042149042143551024576062189730375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH3) = N3.frac (-1255825823576371678474235043995791042149042143551024576062189730375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-1255825823576371678474235043995791042149042143551024576062189730375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298925609516248412184875492109653685954077912146412112547596519494655133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH3)) = N3.frac (298925609516248412184875492109653685954077912146412112547596519494655133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298925609516248412184875492109653685954077912146412112547596519494655133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298925609516248412184875492109653685954077912146412112547596519494655133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH3)) = q11EdgeS000G005082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P03AtanDown ^ 2) 2 3 q11EdgeS000G005082P03AtanH3 q11EdgeS000G005082P03AtanH2 q11EdgeS000G005082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16d5a9528076a228 : q11EdgeS000G005082P03AtanH1 = N3.frac (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanH1_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 1 5 = q11EdgeS000G005082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH1 = N3.frac (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16d5a9528076a228
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P03AtanH2 = N3.frac (298925609516248412184875492109653685954077912146412112547596519494655133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d3c80af31932b701
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2222003850207510121 : Int) * (298925609516248412184875492109653685954077912146412112547596519494655133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-664213855270730698831895714716836500094260825629716185760322121754341131967776795502101093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH2) = N3.frac (-664213855270730698831895714716836500094260825629716185760322121754341131967776795502101093) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-664213855270730698831895714716836500094260825629716185760322121754341131967776795502101093 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH2)) = N3.frac (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH2)) = q11EdgeS000G005082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P03AtanDown ^ 2) 1 4 q11EdgeS000G005082P03AtanH2 q11EdgeS000G005082P03AtanH1 q11EdgeS000G005082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_92c826988b76cc42 : q11EdgeS000G005082P03AtanH0 = N3.frac (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanH0_exact : hsum (-q11EdgeS000G005082P03AtanDown ^ 2) 0 6 = q11EdgeS000G005082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge8 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (-2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P03AtanH0 = N3.frac (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_92c826988b76cc42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P03AtanH1 = N3.frac (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_16d5a9528076a228
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2222003850207510121 : Int) * (37643760628806032143542044426090591579731041654120872195570115181947212078494494553473681407387 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-83644581053496885649152751167280633946385390735638515985017411217158446000571072095643605023512497039112326663827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH1) = N3.frac (-83644581053496885649152751167280633946385390735638515985017411217158446000571072095643605023512497039112326663827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-83644581053496885649152751167280633946385390735638515985017411217158446000571072095643605023512497039112326663827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH1)) = N3.frac (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P03AtanDown ^ 2)) * q11EdgeS000G005082P03AtanH1)) = q11EdgeS000G005082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P03AtanDown ^ 2) 0 5 q11EdgeS000G005082P03AtanH1 q11EdgeS000G005082P03AtanH0 q11EdgeS000G005082P03AtanH1_exact hBridge33
theorem q11EdgeS000G005082P03AtanP0_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65f243f6d571dd53 : q11EdgeS000G005082P03AtanP1 = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanP1_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP1 = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_65f243f6d571dd53
  have hBridge2 : q11EdgeS000G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge10 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2222003850207510121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03AtanP0 * (q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2222003850207510121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (2222003850207510121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P03AtanP0 * (q11EdgeS000G005082P03AtanDown ^ 2)) = q11EdgeS000G005082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03AtanDown ^ 2) 0 q11EdgeS000G005082P03AtanP0 q11EdgeS000G005082P03AtanP1 q11EdgeS000G005082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c175e692f2037e4d : q11EdgeS000G005082P03AtanP2 = N3.frac (4937301110336999075594992150317434641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanP2_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP2 = N3.frac (4937301110336999075594992150317434641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c175e692f2037e4d
  have hBridge2 : q11EdgeS000G005082P03AtanP1 = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_65f243f6d571dd53
  have hBridge3 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge10 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2222003850207510121 : Int) * (2222003850207510121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4937301110336999075594992150317434641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03AtanP1 * (q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (4937301110336999075594992150317434641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4937301110336999075594992150317434641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4937301110336999075594992150317434641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P03AtanP1 * (q11EdgeS000G005082P03AtanDown ^ 2)) = q11EdgeS000G005082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03AtanDown ^ 2) 1 q11EdgeS000G005082P03AtanP1 q11EdgeS000G005082P03AtanP2 q11EdgeS000G005082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_738445f0990d347b : q11EdgeS000G005082P03AtanP3 = N3.frac (10970702076802626694237978627678723462531788900763501561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanP3_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP3 = N3.frac (10970702076802626694237978627678723462531788900763501561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_738445f0990d347b
  have hBridge2 : q11EdgeS000G005082P03AtanP2 = N3.frac (4937301110336999075594992150317434641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c175e692f2037e4d
  have hBridge3 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge10 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4937301110336999075594992150317434641 : Int) * (2222003850207510121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10970702076802626694237978627678723462531788900763501561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03AtanP2 * (q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (10970702076802626694237978627678723462531788900763501561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10970702076802626694237978627678723462531788900763501561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10970702076802626694237978627678723462531788900763501561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P03AtanP2 * (q11EdgeS000G005082P03AtanDown ^ 2)) = q11EdgeS000G005082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03AtanDown ^ 2) 2 q11EdgeS000G005082P03AtanP2 q11EdgeS000G005082P03AtanP3 q11EdgeS000G005082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eb694e9ddc6839a3 : q11EdgeS000G005082P03AtanP4 = N3.frac (24376942254134963920121825685358993044655991539719278889166901051306798881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanP4_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP4 = N3.frac (24376942254134963920121825685358993044655991539719278889166901051306798881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eb694e9ddc6839a3
  have hBridge2 : q11EdgeS000G005082P03AtanP3 = N3.frac (10970702076802626694237978627678723462531788900763501561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_738445f0990d347b
  have hBridge3 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge10 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10970702076802626694237978627678723462531788900763501561 : Int) * (2222003850207510121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (24376942254134963920121825685358993044655991539719278889166901051306798881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03AtanP3 * (q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (24376942254134963920121825685358993044655991539719278889166901051306798881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24376942254134963920121825685358993044655991539719278889166901051306798881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (24376942254134963920121825685358993044655991539719278889166901051306798881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P03AtanP3 * (q11EdgeS000G005082P03AtanDown ^ 2)) = q11EdgeS000G005082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03AtanDown ^ 2) 3 q11EdgeS000G005082P03AtanP3 q11EdgeS000G005082P03AtanP4 q11EdgeS000G005082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b864c6aac6742fc : q11EdgeS000G005082P03AtanP5 = N3.frac (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanP5_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP5 = N3.frac (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b864c6aac6742fc
  have hBridge2 : q11EdgeS000G005082P03AtanP4 = N3.frac (24376942254134963920121825685358993044655991539719278889166901051306798881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eb694e9ddc6839a3
  have hBridge3 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge10 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24376942254134963920121825685358993044655991539719278889166901051306798881 : Int) * (2222003850207510121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03AtanP4 * (q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P03AtanP4 * (q11EdgeS000G005082P03AtanDown ^ 2)) = q11EdgeS000G005082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03AtanDown ^ 2) 4 q11EdgeS000G005082P03AtanP4 q11EdgeS000G005082P03AtanP5 q11EdgeS000G005082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d4a6c79f43843e9 : q11EdgeS000G005082P03AtanP6 = N3.frac (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanP6_exact : (q11EdgeS000G005082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P03AtanP6 = N3.frac (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d4a6c79f43843e9
  have hBridge2 : q11EdgeS000G005082P03AtanP5 = N3.frac (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b864c6aac6742fc
  have hBridge3 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1490638739 : Int) * (1490638739 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2222003850207510121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P03AtanDown ^ 2) = (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanDown) := pow_two q11EdgeS000G005082P03AtanDown
  have hBridge10 : (q11EdgeS000G005082P03AtanDown ^ 2) = N3.frac (2222003850207510121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54165659544974030486887348255291685560058587701958388818734701296896523871109392893918974601 : Int) * (2222003850207510121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P03AtanP5 * (q11EdgeS000G005082P03AtanDown ^ 2)) = N3.frac (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P03AtanP5 * (q11EdgeS000G005082P03AtanDown ^ 2)) = q11EdgeS000G005082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P03AtanDown ^ 2) 5 q11EdgeS000G005082P03AtanP5 q11EdgeS000G005082P03AtanP6 q11EdgeS000G005082P03AtanP5_exact hBridge19
def q11EdgeS000G005082P03AtanSeries : QI := ⟨((12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Rat) / (45045 * 2 ^ 494)), ((12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G005082P03AtanShifted : QI := ⟨((12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Rat) / (45045 * 2 ^ 494)), ((12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G005082P03AtanPositive : QI := ⟨((68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G005082P03AtanValue : QI := ⟨((1721146329669 : Rat) / 1099511627776), ((1721146329671 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c396065680d5e011 : q11EdgeS000G005082P03AtanSeries.lo = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38e0f6eb230278f4 : q11EdgeS000G005082P03AtanSeries.hi = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanSeries_exact : atser q11EdgeS000G005082P03AtanRatio = q11EdgeS000G005082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P03AtanRatio q11EdgeS000G005082P03AtanDown q11EdgeS000G005082P03AtanUp q11EdgeS000G005082P03AtanH0 q11EdgeS000G005082P03AtanP6 q11EdgeS000G005082P03AtanSeries
    q11EdgeS000G005082P03AtanDown_exact q11EdgeS000G005082P03AtanUp_exact q11EdgeS000G005082P03AtanH0_exact q11EdgeS000G005082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03AtanDown = N3.frac (1490638739) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G005082P03AtanUp = N3.frac (5962554957) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P03AtanH0 = N3.frac (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_92c826988b76cc42
  have hBridge7 : q11EdgeS000G005082P03AtanP6 = N3.frac (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d4a6c79f43843e9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1490638739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1490638739 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1490638739 : Int) * (8532913322325625907523530468936184084028634650369437655511567272945746962693864101962306392218491030965146261824156013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (12719491154787771550176606071043112114488313995118404430950879039657517067883061627986459826028210882880695576676123758957587607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanH0) = N3.frac (12719491154787771550176606071043112114488313995118404430950879039657517067883061627986459826028210882880695576676123758957587607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1490638739 : Int) * (120356304057961466458103428347740590737264304660175902796147955611044754026239829374423901675127880433649436721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) = N3.frac (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) / (13 : Rat)) = N3.frac (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12719491154787771550176606071043112114488313995118404430950879039657517067883061627986459826028210882880695576676123758957587607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanH0) - ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) / (13 : Rat))) = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12719491154787771550176606071043112114488313995118404430950879039657517067883061627986459826028210882880695576676123758957587607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (179407769311660263271698090763852887675710743408356431262236562609475726614239312170266403644472611353357969521851734819 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (12493748531373551685450891652109722698185875039240156001685369288394639996554221738596322737459346320741942557790104302130149621859305914072768764366011 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanH0) + ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) / (13 : Rat))) = N3.frac (12493748531373551685450891652109722698185875039240156001685369288394639996554221738596322737459346320741942557790104302130149621859305914072768764366011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5962554957 : Int) * 274877906944 - (1490638739 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G005082P03AtanUp - q11EdgeS000G005082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12493748531373551685450891652109722698185875039240156001685369288394639996554221738596322737459346320741942557790104302130149621859305914072768764366011 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanH0) + ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P03AtanUp - q11EdgeS000G005082P03AtanDown)) = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P03AtanSeries.lo = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c396065680d5e011
  have hBridge52 : q11EdgeS000G005082P03AtanSeries.hi = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_38e0f6eb230278f4
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanH0) - ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) / (13 : Rat))) = q11EdgeS000G005082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanH0) + ((q11EdgeS000G005082P03AtanDown * q11EdgeS000G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P03AtanUp - q11EdgeS000G005082P03AtanDown)) = q11EdgeS000G005082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eb7e5c3b37982b53 : q11EdgeS000G005082P03AtanShifted.lo = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3971ec4d67ec27e9 : q11EdgeS000G005082P03AtanShifted.hi = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanShifted_exact : atanS q11EdgeS000G005082P03AtanReduced = q11EdgeS000G005082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P03AtanReduced q11EdgeS000G005082P03AtanRatio q11EdgeS000G005082P03AtanIndex q11EdgeS000G005082P03AtanSeries q11EdgeS000G005082P03AtanShifted
    q11EdgeS000G005082P03AtanIndex_exact q11EdgeS000G005082P03AtanRatio_exact q11EdgeS000G005082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03AtanSeries.lo = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c396065680d5e011
  have hBridge5 : q11EdgeS000G005082P03AtanSeries.hi = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_38e0f6eb230278f4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P03AtanSeries.lo) = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P03AtanSeries.hi) = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P03AtanShifted.lo = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eb7e5c3b37982b53
  have hBridge17 : q11EdgeS000G005082P03AtanShifted.hi = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3971ec4d67ec27e9
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P03AtanSeries.lo) = q11EdgeS000G005082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P03AtanSeries.hi) = q11EdgeS000G005082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6164e809ebfe3843 : q11EdgeS000G005082P03AtanPositive.lo = N3.frac (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8dddb6f80ec2cf9 : q11EdgeS000G005082P03AtanPositive.hi = N3.frac (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P03AtanPositive_exact : atanP q11EdgeS000G005082P03AtanMagnitude = q11EdgeS000G005082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P03AtanMagnitude q11EdgeS000G005082P03AtanReduced q11EdgeS000G005082P03AtanShifted q11EdgeS000G005082P03AtanPositive
    q11EdgeS000G005082P03AtanReduced_exact q11EdgeS000G005082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03AtanMagnitude = N3.frac (34792699314916744911) (188677751562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (188677751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188677751562499999 rfl
  have hInt7 : (1 : Int) * 188677751562500000 < (34792699314916744911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34604021563354244910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P03AtanShifted.lo = N3.frac (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eb7e5c3b37982b53
  have hBridge24 : q11EdgeS000G005082P03AtanShifted.hi = N3.frac (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3971ec4d67ec27e9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (12493748533468940506948210844736557317470045551237581607583624778018942461968103129512675342657955977023637265673915360418422260900334146415869383855291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P03AtanShifted.hi) = N3.frac (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (12493748531373551685450891650866426856856069414767288232691868776801964544734311669949023358575679535305264124450158124873954425180535185286336242070341 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P03AtanShifted.lo) = N3.frac (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P03AtanPositive.lo = N3.frac (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6164e809ebfe3843
  have hBridge46 : q11EdgeS000G005082P03AtanPositive.hi = N3.frac (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8dddb6f80ec2cf9
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P03AtanShifted.hi) = q11EdgeS000G005082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P03AtanShifted.lo) = q11EdgeS000G005082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P03AtanValue_exact : atanI q11EdgeS000G005082P03AtanArgument = q11EdgeS000G005082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P03AtanArgument q11EdgeS000G005082P03AtanMagnitude q11EdgeS000G005082P03AtanPositive q11EdgeS000G005082P03AtanValue
    q11EdgeS000G005082P03AtanMagnitude_exact q11EdgeS000G005082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03AtanArgument = N3.frac (34792699314916744911) (188677751562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (188677751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188677751562499999 rfl
  have hInt7 : (0 : Int) * 188677751562500000 ≤ (34792699314916744911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34792699314916744911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P03AtanPositive.lo = N3.frac (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6164e809ebfe3843
  have hBridge10 : q11EdgeS000G005082P03AtanPositive.hi = N3.frac (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8dddb6f80ec2cf9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721146329669 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29808320602729622186322176082690075409043250122245562395110238331299893039465188176983674425014395228768042163218408350379537581938388686182264810651384978296052645888 rfl
  have hInt13 : (68787971102733301254297793145355834037356449730408209668395659709254789121234732248126640395840634206633941970758259404014203885167747607439882182842317467163458227313 : Int) * 1099511627776 < ((1721146329669 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14135167975077837208235338672320292166721000920361820570655613308176628827764918809991071953890290971511459121895267064722166813209592817449560494948615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P03AtanPositive.lo) = N3.frac (1721146329669) 1099511627776 := root129_rdn_cert (1721146329669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721146329671 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29808320844311505494101694225179703076461421521971351599420007302473303535282144341095239517151576831496656178589245062236417160380571516662007426346226466087675887615 rfl
  have hInt17 : (68787971102773267624556445661980492413976568086815522656155686637708811485229550265547267710073373571405057866143531378479202844148396378518868433505056695665504072591 : Int) * 1099511627776 ≤ (1721146329671 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14135167733495953900455820529830664499302829520636031366345844337003218331947962645879506861753109368782845106524430352865287234767409986969817879253773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G005082P03AtanPositive.hi) = N3.frac (1721146329671) 1099511627776 := root129_rup_cert (1721146329671 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P03AtanValue.lo = N3.frac (1721146329669) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082P03AtanValue.hi = N3.frac (1721146329671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721146329669 : Int) * 1099511627776 = (1721146329669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P03AtanPositive.lo) = q11EdgeS000G005082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721146329671 : Int) * 1099511627776 = (1721146329671 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P03AtanPositive.hi) = q11EdgeS000G005082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P03 : EV := ⟨⟨((-811108373773 : Rat) / 1099511627776), ((-101388546721 : Rat) / 137438953472)⟩, ⟨((634845629481 : Rat) / 1099511627776), ((1269691258967 : Rat) / 2199023255552)⟩, ⟨((1721146329669 : Rat) / 1099511627776), ((1721146329671 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082P03AtU_exact : edge q11EdgeS000G005082P03U q11EdgeS000G005082Y = q11EdgeS000G005082P03 := by
  refine q11Edge082_exact q11EdgeS000G005082P03U q11EdgeS000G005082Y q11EdgeS000G005082P03LogArgument q11EdgeS000G005082P03AtanArgument q11EdgeS000G005082P03LogValue q11EdgeS000G005082P03AtanValue q11EdgeS000G005082P03
    q11EdgeS000G005082P03LogArgument_exact q11EdgeS000G005082P03AtanArgument_exact q11EdgeS000G005082P03LogValue_exact q11EdgeS000G005082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P03U = N3.frac (34792699314916744911) (19531597568476851250) := rfl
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
  have hInt17 : 0 < (19531597568476851250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19531597568476851249 rfl
  have hInt18 : (0 : Int) * 19531597568476851250 ≤ (34792699314916744911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34792699314916744911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P03LogValue.lo = N3.frac (634845629481) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082P03LogValue.hi = N3.frac (1269691258967) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634845629481 : Int) * (1099511627776 : Int) = (634845629481 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) = N3.frac (634845629481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269691258967 : Int) * (2199023255552 : Int) = (1269691258967 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) = N3.frac (1269691258967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P03AtanValue.lo = N3.frac (1721146329669) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082P03AtanValue.hi = N3.frac (1721146329671) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634845629481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464665998295 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464665998295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4295043727116349268572504064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34792699314916744911 : Int) * (-464665998295 : Int) * (4295043727116349268572504064000 : Int) = (-3233396872108710371776335185349 : Int) * 19531597568476851250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) - (1 : Rat))) = N3.frac (-3233396872108710371776335185349) (4295043727116349268572504064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1721146329669 : Int) * (1073760931779087317143126016 : Int) = (16237100979599815242890625 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.lo) = N3.frac (16237100979599815242890625) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4295043727116349268572504064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4295043727116349268572504064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3233396872108710371776335185349 : Int) * 1073760931779087317143126016 + (16237100979599815242890625 : Int) * 4295043727116349268572504064000) * (4295043727116349268572504064000 : Int) = (-3168448468190311110804772685349 : Int) * 4295043727116349268572504064000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.lo)) = N3.frac (-3168448468190311110804772685349) (4295043727116349268572504064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269691258967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929331996585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929331996585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19531597568476851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8590087454232698537145008128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34792699314916744911 : Int) * (-929331996585 : Int) * (8590087454232698537145008128000 : Int) = (-6466793744182628044237753625787 : Int) * 19531597568476851250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) - (1 : Rat))) = N3.frac (-6466793744182628044237753625787) (8590087454232698537145008128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1721146329671 : Int) * (1073760931779087317143126016 : Int) = (16237100979618683018046875 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.hi) = N3.frac (16237100979618683018046875) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8590087454232698537145008128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8590087454232698537145008128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6466793744182628044237753625787 : Int) * 1073760931779087317143126016 + (16237100979618683018046875 : Int) * 8590087454232698537145008128000) * (8590087454232698537145008128000 : Int) = (-6336896936345678580093378625787 : Int) * 8590087454232698537145008128000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.hi)) = N3.frac (-6336896936345678580093378625787) (8590087454232698537145008128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4295043727116349268572504064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-811108373773 : Int) * 4295043727116349268572504064000 ≤ (-3168448468190311110804772685349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964111599707471875731856818176 rfl
  have hInt80 : (-3168448468190311110804772685349 : Int) * 1099511627776 < ((-811108373773 : Int)+1) * 4295043727116349268572504064000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3330932127408877392840647245823 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.lo))) = N3.frac (-811108373773) 1099511627776 := root129_rdn_cert (-811108373773 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8590087454232698537145008128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-811108373768 : Int)-1) * 8590087454232698537145008128000 < (-6336896936345678580093378625787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5988813546345659919816655372287 rfl
  have hInt84 : (-6336896936345678580093378625787 : Int) * 1099511627776 ≤ (-811108373768 : Int) * 8590087454232698537145008128000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2601273907887038617328352755712 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.hi))) = N3.frac (-811108373768) 1099511627776 := root129_rup_cert (-811108373768 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P03.g.lo = N3.frac (-811108373773) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-811108373773 : Int) * 1099511627776 = (-811108373773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.lo))) = q11EdgeS000G005082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P03.g.hi = N3.frac (-101388546721) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-811108373768 : Int) * 137438953472 = (-101388546721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P03AtanValue.hi))) = q11EdgeS000G005082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P03.l.lo = N3.frac (634845629481) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634845629481 : Int) * 1099511627776 = (634845629481 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.lo) = q11EdgeS000G005082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P03.l.hi = N3.frac (1269691258967) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269691258967 : Int) * 2199023255552 = (1269691258967 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P03LogValue.hi) = q11EdgeS000G005082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P03.a.lo = N3.frac (1721146329669) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721146329669 : Int) * 1099511627776 = (1721146329669 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082P03AtanValue.lo = q11EdgeS000G005082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P03.a.hi = N3.frac (1721146329671) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721146329671 : Int) * 1099511627776 = (1721146329671 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082P03AtanValue.hi = q11EdgeS000G005082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P03_exact : edge (q11EdgeS000G005082X - pinnedEdge 3) q11EdgeS000G005082Y = q11EdgeS000G005082P03 := by
  rw [q11EdgeS000G005082P03U_exact]
  exact q11EdgeS000G005082P03AtU_exact

end Li2Lean.P0.Q11Data
end
