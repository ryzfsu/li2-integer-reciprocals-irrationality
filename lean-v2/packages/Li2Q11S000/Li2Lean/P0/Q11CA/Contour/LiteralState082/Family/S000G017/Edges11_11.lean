/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082F02U : Rat := ((6133529235566532249989 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082F02LogArgument : Rat := ((37621657266770522203952303647107598790500121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082F02AtanArgument : Rat := ((6133529235566532249989 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082F02U_exact : q11EdgeS000G017082X + frequencyEdge 2 = q11EdgeS000G017082F02U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 2 + (5 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (6133529235566532249989 : Int) * 1250225225792208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G017082X + frequencyEdge 2) = N3.frac (6133529235566532249989) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082F02U = N3.frac (6133529235566532249989) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133529235566532249989 : Int) * 1250225225792208805000 = (6133529235566532249989 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X + frequencyEdge 2) = q11EdgeS000G017082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082F02LogArgument_exact : q11EdgeS000G017082F02U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082F02LogArgument := by
  have hBridge1 : q11EdgeS000G017082F02U = N3.frac (6133529235566532249989) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133529235566532249989 : Int) * (6133529235566532249989 : Int) * (1563063115207179488583807040719528025000000 : Int) = (37620180883549369461076678647107598790500121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082F02U * q11EdgeS000G017082F02U) = N3.frac (37620180883549369461076678647107598790500121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02U ^ 2) = (q11EdgeS000G017082F02U * q11EdgeS000G017082F02U) := pow_two q11EdgeS000G017082F02U
  have hBridge8 : (q11EdgeS000G017082F02U ^ 2) = N3.frac (37620180883549369461076678647107598790500121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37620180883549369461076678647107598790500121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (37621657266770522203952303647107598790500121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082F02U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (37621657266770522203952303647107598790500121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082F02LogArgument = N3.frac (37621657266770522203952303647107598790500121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37621657266770522203952303647107598790500121 : Int) * 1563063115207179488583807040719528025000000 = (37621657266770522203952303647107598790500121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082F02U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082F02AtanArgument_exact : q11EdgeS000G017082F02U / q11EdgeS000G017082Y = q11EdgeS000G017082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G017082F02U = N3.frac (6133529235566532249989) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133529235566532249989 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (6133529235566532249989 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082F02U / q11EdgeS000G017082Y) = N3.frac (6133529235566532249989) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082F02AtanArgument = N3.frac (6133529235566532249989) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133529235566532249989 : Int) * 38423732525000000000 = (6133529235566532249989 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082F02U / q11EdgeS000G017082Y) = q11EdgeS000G017082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082F02LogK : Int := 5
def q11EdgeS000G017082F02LogDown : Rat := ((827010942859 : Rat) / 1099511627776)
def q11EdgeS000G017082F02LogUp : Rat := ((206752735715 : Rat) / 274877906944)
def q11EdgeS000G017082F02LogY : Rat := ((-272500684917 : Rat) / 1926522570635)
theorem q11EdgeS000G017082F02LogK_exact : logRed q11EdgeS000G017082F02LogArgument = q11EdgeS000G017082F02LogK := by
  have hBridge1 : q11EdgeS000G017082F02LogArgument = N3.frac (37621657266770522203952303647107598790500121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (457084590667973528292486469823401030946281 : Int) * 37621657266770522203952303647107598790500121 + (-11001654152496125423242899156361918575675115 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082F02LogArgument.num = (37621657266770522203952303647107598790500121 : Int) ∧ q11EdgeS000G017082F02LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (457084590667973528292486469823401030946281) (-11001654152496125423242899156361918575675115) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37621657266770522203952303647107598790500121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37621657266770522203952303647107598790500121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37621657266770522203952303647107598790500121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25009009843314871817340912651512448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37621657266770522203952303647107598790500121 : Int) * 1 * (25009009843314871817340912651512448400000000 : Int) = (37621657266770522203952303647107598790500121 : Int) * 1563063115207179488583807040719528025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082F02LogArgument / pow2z (4 : Int)) = N3.frac (37621657266770522203952303647107598790500121) (25009009843314871817340912651512448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25009009843314871817340912651512448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25009009843314871817340912651512448399999999 rfl
  have hInt41 : (4 : Int) * 25009009843314871817340912651512448400000000 < (37621657266770522203952303647107598790500121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12828932427052079342493260335273002771500362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G017082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37621657266770522203952303647107598790500121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G017082F02LogDown_exact : rdn (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK) = q11EdgeS000G017082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogArgument = N3.frac (37621657266770522203952303647107598790500121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50018019686629743634681825303024896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37621657266770522203952303647107598790500121 : Int) * 1 * (50018019686629743634681825303024896800000000 : Int) = (37621657266770522203952303647107598790500121 : Int) * 1563063115207179488583807040719528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK) = N3.frac (37621657266770522203952303647107598790500121) (50018019686629743634681825303024896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50018019686629743634681825303024896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827010942859 : Int) * 50018019686629743634681825303024896800000000 ≤ (37621657266770522203952303647107598790500121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37947943769478447370554133042344894634960896 rfl
  have hInt18 : (37621657266770522203952303647107598790500121 : Int) * 1099511627776 < ((827010942859 : Int)+1) * 50018019686629743634681825303024896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12070075917151296264127692260680002165039103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK)) = N3.frac (827010942859) 1099511627776 := root129_rdn_cert (827010942859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F02LogDown = N3.frac (827010942859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827010942859 : Int) * 1099511627776 = (827010942859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK)) = q11EdgeS000G017082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F02LogUp_exact : rup (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK) = q11EdgeS000G017082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogArgument = N3.frac (37621657266770522203952303647107598790500121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50018019686629743634681825303024896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37621657266770522203952303647107598790500121 : Int) * 1 * (50018019686629743634681825303024896800000000 : Int) = (37621657266770522203952303647107598790500121 : Int) * 1563063115207179488583807040719528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK) = N3.frac (37621657266770522203952303647107598790500121) (50018019686629743634681825303024896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50018019686629743634681825303024896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827010942860 : Int)-1) * 50018019686629743634681825303024896800000000 < (37621657266770522203952303647107598790500121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37947943769478447370554133042344894634960895 rfl
  have hInt18 : (37621657266770522203952303647107598790500121 : Int) * 1099511627776 ≤ (827010942860 : Int) * 50018019686629743634681825303024896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12070075917151296264127692260680002165039104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK)) = N3.frac (827010942860) 1099511627776 := root129_rup_cert (827010942860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F02LogUp = N3.frac (206752735715) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827010942860 : Int) * 274877906944 = (206752735715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082F02LogArgument / pow2z q11EdgeS000G017082F02LogK)) = q11EdgeS000G017082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F02LogY_exact : logCoordinate q11EdgeS000G017082F02LogDown = q11EdgeS000G017082F02LogY := by
  have hBridge1 : q11EdgeS000G017082F02LogDown = N3.frac (827010942859) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((827010942859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272500684917 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082F02LogDown - (1 : Rat)) = N3.frac (-272500684917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((827010942859 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926522570635 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082F02LogDown + (1 : Rat)) = N3.frac (1926522570635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272500684917 : Int) * 1099511627776 * (1926522570635 : Int) = (-272500684917 : Int) * 1099511627776 * (1926522570635 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082F02LogDown - (1 : Rat)) / (q11EdgeS000G017082F02LogDown + (1 : Rat))) = N3.frac (-272500684917) (1926522570635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082F02LogDown = ((q11EdgeS000G017082F02LogDown - (1 : Rat)) / (q11EdgeS000G017082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082F02LogDown = N3.frac (-272500684917) (1926522570635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt23 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272500684917 : Int) * 1926522570635 = (-272500684917 : Int) * 1926522570635 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082F02LogDown = q11EdgeS000G017082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082F02LogH0 : Rat := ((54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068 : Rat) / 54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125)
def q11EdgeS000G017082F02LogH1 : Rat := ((14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461 : Rat) / 43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375)
def q11EdgeS000G017082F02LogH2 : Rat := ((798775281162669468997174340507441392267913905720893379391763528795992663008 : Rat) / 3936727318092365624174353786926519051085204996586074117508024101123547703125)
def q11EdgeS000G017082F02LogH3 : Rat := ((153923206298538666877766477688524850363240976717447 : Rat) / 1060686718960652480259647127553437350941190395848125)
def q11EdgeS000G017082F02LogH4 : Rat := ((41494690976349081209007476 : Rat) / 367437432301442767866019275)
def q11EdgeS000G017082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F02LogP1 : Rat := ((74256623280234111296889 : Rat) / 3711489215166088564303225)
def q11EdgeS000G017082F02LogP2 : Rat := ((5514046100982606587157412226051171049501078321 : Rat) / 13775152194294188055320092565629056505729745400625)
def q11EdgeS000G017082F02LogP3 : Rat := ((409454444070509155658801217614899106613873828921947781542133272643369 : Rat) / 51126328806394358755511088141902844819288376579039923604000313001604515625)
def q11EdgeS000G017082F02LogP4 : Rat := ((30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041 : Rat) / 189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625)
def q11EdgeS000G017082F02LogP5 : Rat := ((2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449 : Rat) / 704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625)
def q11EdgeS000G017082F02LogP6 : Rat := ((167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161 : Rat) / 2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625)
theorem q11EdgeS000G017082F02LogH6_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 6 0 = q11EdgeS000G017082F02LogH6 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082F02LogH5_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 5 1 = q11EdgeS000G017082F02LogH5 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74256623280234111296889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711489215166088564303225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH6)) = q11EdgeS000G017082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 5 0 q11EdgeS000G017082F02LogH6 q11EdgeS000G017082F02LogH5 q11EdgeS000G017082F02LogH6_exact hBridge32
theorem q11EdgeS000G017082F02LogH4_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 4 2 = q11EdgeS000G017082F02LogH4 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH4 = N3.frac (41494690976349081209007476) (367437432301442767866019275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40826381366826974207335475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74256623280234111296889 : Int) * (1 : Int) * (40826381366826974207335475 : Int) = (74256623280234111296889 : Int) * 3711489215166088564303225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH5) = N3.frac (74256623280234111296889) (40826381366826974207335475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40826381366826974207335475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367437432301442767866019275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40826381366826974207335475 + (74256623280234111296889 : Int) * 9) * (367437432301442767866019275 : Int) = (41494690976349081209007476 : Int) * 9 * 40826381366826974207335475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH5)) = N3.frac (41494690976349081209007476) (367437432301442767866019275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367437432301442767866019275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367437432301442767866019275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41494690976349081209007476 : Int) * 367437432301442767866019275 = (41494690976349081209007476 : Int) * 367437432301442767866019275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH5)) = q11EdgeS000G017082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 4 1 q11EdgeS000G017082F02LogH5 q11EdgeS000G017082F02LogH4 q11EdgeS000G017082F02LogH5_exact hBridge32
theorem q11EdgeS000G017082F02LogH3_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 3 3 = q11EdgeS000G017082F02LogH3 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH3 = N3.frac (153923206298538666877766477688524850363240976717447) (1060686718960652480259647127553437350941190395848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F02LogH4 = N3.frac (41494690976349081209007476) (367437432301442767866019275) := rfl
  have hInt19 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367437432301442767866019275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151526674137236068608521018221919621563027199406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74256623280234111296889 : Int) * (41494690976349081209007476 : Int) * (151526674137236068608521018221919621563027199406875 : Int) = (342361737328942609892208495229318400030539615796 : Int) * 3711489215166088564303225 * 367437432301442767866019275 := rfl
  have hBridge23 : ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH4) = N3.frac (342361737328942609892208495229318400030539615796) (151526674137236068608521018221919621563027199406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151526674137236068608521018221919621563027199406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1060686718960652480259647127553437350941190395848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151526674137236068608521018221919621563027199406875 + (342361737328942609892208495229318400030539615796 : Int) * 7) * (1060686718960652480259647127553437350941190395848125 : Int) = (153923206298538666877766477688524850363240976717447 : Int) * 7 * 151526674137236068608521018221919621563027199406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH4)) = N3.frac (153923206298538666877766477688524850363240976717447) (1060686718960652480259647127553437350941190395848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1060686718960652480259647127553437350941190395848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1060686718960652480259647127553437350941190395848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153923206298538666877766477688524850363240976717447 : Int) * 1060686718960652480259647127553437350941190395848125 = (153923206298538666877766477688524850363240976717447 : Int) * 1060686718960652480259647127553437350941190395848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH4)) = q11EdgeS000G017082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 3 2 q11EdgeS000G017082F02LogH4 q11EdgeS000G017082F02LogH3 q11EdgeS000G017082F02LogH4_exact hBridge32
theorem q11EdgeS000G017082F02LogH2_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 2 4 = q11EdgeS000G017082F02LogH2 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH2 = N3.frac (798775281162669468997174340507441392267913905720893379391763528795992663008) (3936727318092365624174353786926519051085204996586074117508024101123547703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F02LogH3 = N3.frac (153923206298538666877766477688524850363240976717447) (1060686718960652480259647127553437350941190395848125) := rfl
  have hInt19 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1060686718960652480259647127553437350941190395848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74256623280234111296889 : Int) * (153923206298538666877766477688524850363240976717447 : Int) * (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) = (11429817544196344162303583122137582050872906403678555890158708571283122383 : Int) * 3711489215166088564303225 * 1060686718960652480259647127553437350941190395848125 := rfl
  have hBridge23 : ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH3) = N3.frac (11429817544196344162303583122137582050872906403678555890158708571283122383) (3936727318092365624174353786926519051085204996586074117508024101123547703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3936727318092365624174353786926519051085204996586074117508024101123547703125 + (11429817544196344162303583122137582050872906403678555890158708571283122383 : Int) * 5) * (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) = (798775281162669468997174340507441392267913905720893379391763528795992663008 : Int) * 5 * 3936727318092365624174353786926519051085204996586074117508024101123547703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH3)) = N3.frac (798775281162669468997174340507441392267913905720893379391763528795992663008) (3936727318092365624174353786926519051085204996586074117508024101123547703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798775281162669468997174340507441392267913905720893379391763528795992663008 : Int) * 3936727318092365624174353786926519051085204996586074117508024101123547703125 = (798775281162669468997174340507441392267913905720893379391763528795992663008 : Int) * 3936727318092365624174353786926519051085204996586074117508024101123547703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH3)) = q11EdgeS000G017082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 2 3 q11EdgeS000G017082F02LogH3 q11EdgeS000G017082F02LogH2 q11EdgeS000G017082F02LogH3_exact hBridge32
theorem q11EdgeS000G017082F02LogH1_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 1 5 = q11EdgeS000G017082F02LogH1 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH1 = N3.frac (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461) (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F02LogH2 = N3.frac (798775281162669468997174340507441392267913905720893379391763528795992663008) (3936727318092365624174353786926519051085204996586074117508024101123547703125) := rfl
  have hInt19 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3936727318092365624174353786926519051085204996586074117508024101123547703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14611120984149534776275103726682823128083628340647503985115591364944403988400830729535717314780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74256623280234111296889 : Int) * (798775281162669468997174340507441392267913905720893379391763528795992663008 : Int) * (14611120984149534776275103726682823128083628340647503985115591364944403988400830729535717314780078125 : Int) = (59314355138859429475476682548703692965449818119288817599951215518160558816360288565282931615782112 : Int) * 3711489215166088564303225 * 3936727318092365624174353786926519051085204996586074117508024101123547703125 := rfl
  have hBridge23 : ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH2) = N3.frac (59314355138859429475476682548703692965449818119288817599951215518160558816360288565282931615782112) (14611120984149534776275103726682823128083628340647503985115591364944403988400830729535717314780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14611120984149534776275103726682823128083628340647503985115591364944403988400830729535717314780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14611120984149534776275103726682823128083628340647503985115591364944403988400830729535717314780078125 + (59314355138859429475476682548703692965449818119288817599951215518160558816360288565282931615782112 : Int) * 3) * (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 : Int) = (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461 : Int) * 3 * 14611120984149534776275103726682823128083628340647503985115591364944403988400830729535717314780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH2)) = N3.frac (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461) (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461 : Int) * 43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 = (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461 : Int) * 43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH2)) = q11EdgeS000G017082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 1 4 q11EdgeS000G017082F02LogH2 q11EdgeS000G017082F02LogH1 q11EdgeS000G017082F02LogH2_exact hBridge32
theorem q11EdgeS000G017082F02LogH0_exact : hsum (q11EdgeS000G017082F02LogY ^ 2) 0 6 = q11EdgeS000G017082F02LogH0 := by
  have hBridge1 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt2 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge6 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge8 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F02LogH0 = N3.frac (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068) (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F02LogH1 = N3.frac (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461) (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375) := rfl
  have hInt19 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74256623280234111296889 : Int) * (14789064049566113064701533774328934206979977795005370437915445011498885664849911595231566109627424461 : Int) * (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) = (366061985931961464087948822675288094883744446489784031847593652857456089214639264236396864257371833375776489589721863933943 : Int) * 3711489215166088564303225 * 43833362952448604328825311180048469384250885021942511955346774094833211965202492188607151944340234375 := rfl
  have hBridge23 : ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH1) = N3.frac (366061985931961464087948822675288094883744446489784031847593652857456089214639264236396864257371833375776489589721863933943) (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 + (366061985931961464087948822675288094883744446489784031847593652857456089214639264236396864257371833375776489589721863933943 : Int) * 1) * (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) = (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068 : Int) * 1 * 54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH1)) = N3.frac (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068) (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068 : Int) * 54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 = (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068 : Int) * 54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F02LogY ^ 2) * q11EdgeS000G017082F02LogH1)) = q11EdgeS000G017082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 0 5 q11EdgeS000G017082F02LogH1 q11EdgeS000G017082F02LogH0 q11EdgeS000G017082F02LogH1_exact hBridge32
theorem q11EdgeS000G017082F02LogP0_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F02LogP0 := by
  have hBridge1 : q11EdgeS000G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082F02LogP1_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F02LogP1 := by
  have hBridge1 : q11EdgeS000G017082F02LogP1 = N3.frac (74256623280234111296889) (3711489215166088564303225) := rfl
  have hBridge2 : q11EdgeS000G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt4 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge8 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge10 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74256623280234111296889 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1 * 3711489215166088564303225 := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogP0 * (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74256623280234111296889 : Int) * 3711489215166088564303225 = (74256623280234111296889 : Int) * 3711489215166088564303225 := rfl
  have hBridge19 : (q11EdgeS000G017082F02LogP0 * (q11EdgeS000G017082F02LogY ^ 2)) = q11EdgeS000G017082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 0 q11EdgeS000G017082F02LogP0 q11EdgeS000G017082F02LogP1 q11EdgeS000G017082F02LogP0_exact hBridge19
theorem q11EdgeS000G017082F02LogP2_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F02LogP2 := by
  have hBridge1 : q11EdgeS000G017082F02LogP2 = N3.frac (5514046100982606587157412226051171049501078321) (13775152194294188055320092565629056505729745400625) := rfl
  have hBridge2 : q11EdgeS000G017082F02LogP1 = N3.frac (74256623280234111296889) (3711489215166088564303225) := rfl
  have hBridge3 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt4 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge8 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge10 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge9.trans hBridge8
  have hInt11 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13775152194294188055320092565629056505729745400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74256623280234111296889 : Int) * (74256623280234111296889 : Int) * (13775152194294188055320092565629056505729745400625 : Int) = (5514046100982606587157412226051171049501078321 : Int) * 3711489215166088564303225 * 3711489215166088564303225 := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogP1 * (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (5514046100982606587157412226051171049501078321) (13775152194294188055320092565629056505729745400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13775152194294188055320092565629056505729745400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13775152194294188055320092565629056505729745400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5514046100982606587157412226051171049501078321 : Int) * 13775152194294188055320092565629056505729745400625 = (5514046100982606587157412226051171049501078321 : Int) * 13775152194294188055320092565629056505729745400625 := rfl
  have hBridge19 : (q11EdgeS000G017082F02LogP1 * (q11EdgeS000G017082F02LogY ^ 2)) = q11EdgeS000G017082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 1 q11EdgeS000G017082F02LogP1 q11EdgeS000G017082F02LogP2 q11EdgeS000G017082F02LogP1_exact hBridge19
theorem q11EdgeS000G017082F02LogP3_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F02LogP3 := by
  have hBridge1 : q11EdgeS000G017082F02LogP3 = N3.frac (409454444070509155658801217614899106613873828921947781542133272643369) (51126328806394358755511088141902844819288376579039923604000313001604515625) := rfl
  have hBridge2 : q11EdgeS000G017082F02LogP2 = N3.frac (5514046100982606587157412226051171049501078321) (13775152194294188055320092565629056505729745400625) := rfl
  have hBridge3 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt4 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge8 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge10 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge9.trans hBridge8
  have hInt11 : (13775152194294188055320092565629056505729745400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51126328806394358755511088141902844819288376579039923604000313001604515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5514046100982606587157412226051171049501078321 : Int) * (74256623280234111296889 : Int) * (51126328806394358755511088141902844819288376579039923604000313001604515625 : Int) = (409454444070509155658801217614899106613873828921947781542133272643369 : Int) * 13775152194294188055320092565629056505729745400625 * 3711489215166088564303225 := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogP2 * (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (409454444070509155658801217614899106613873828921947781542133272643369) (51126328806394358755511088141902844819288376579039923604000313001604515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51126328806394358755511088141902844819288376579039923604000313001604515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51126328806394358755511088141902844819288376579039923604000313001604515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409454444070509155658801217614899106613873828921947781542133272643369 : Int) * 51126328806394358755511088141902844819288376579039923604000313001604515625 = (409454444070509155658801217614899106613873828921947781542133272643369 : Int) * 51126328806394358755511088141902844819288376579039923604000313001604515625 := rfl
  have hBridge19 : (q11EdgeS000G017082F02LogP2 * (q11EdgeS000G017082F02LogY ^ 2)) = q11EdgeS000G017082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 2 q11EdgeS000G017082F02LogP2 q11EdgeS000G017082F02LogP3 q11EdgeS000G017082F02LogP2_exact hBridge19
theorem q11EdgeS000G017082F02LogP4_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F02LogP4 := by
  have hBridge1 : q11EdgeS000G017082F02LogP4 = N3.frac (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041) (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625) := rfl
  have hBridge2 : q11EdgeS000G017082F02LogP3 = N3.frac (409454444070509155658801217614899106613873828921947781542133272643369) (51126328806394358755511088141902844819288376579039923604000313001604515625) := rfl
  have hBridge3 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt4 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge8 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge10 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge9.trans hBridge8
  have hInt11 : (51126328806394358755511088141902844819288376579039923604000313001604515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409454444070509155658801217614899106613873828921947781542133272643369 : Int) * (74256623280234111296889 : Int) * (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 : Int) = (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041 : Int) * 51126328806394358755511088141902844819288376579039923604000313001604515625 * 3711489215166088564303225 := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogP3 * (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041) (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041 : Int) * 189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 = (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041 : Int) * 189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 := rfl
  have hBridge19 : (q11EdgeS000G017082F02LogP3 * (q11EdgeS000G017082F02LogY ^ 2)) = q11EdgeS000G017082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 3 q11EdgeS000G017082F02LogP3 q11EdgeS000G017082F02LogP4 q11EdgeS000G017082F02LogP3_exact hBridge19
theorem q11EdgeS000G017082F02LogP5_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F02LogP5 := by
  have hBridge1 : q11EdgeS000G017082F02LogP5 = N3.frac (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449) (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625) := rfl
  have hBridge2 : q11EdgeS000G017082F02LogP4 = N3.frac (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041) (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625) := rfl
  have hBridge3 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt4 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge8 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge10 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge9.trans hBridge8
  have hInt11 : (189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30404704403761486040464793647424693401277861676926506417255061186124946899884536941776179041 : Int) * (74256623280234111296889 : Int) * (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 : Int) = (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449 : Int) * 189754817975967984107468879567309391273813355073344207598903783960316934914296502980983341750390625 * 3711489215166088564303225 := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogP4 * (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449) (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449 : Int) * 704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 = (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449 : Int) * 704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 := rfl
  have hBridge19 : (q11EdgeS000G017082F02LogP4 * (q11EdgeS000G017082F02LogY ^ 2)) = q11EdgeS000G017082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 4 q11EdgeS000G017082F02LogP4 q11EdgeS000G017082F02LogP5 q11EdgeS000G017082F02LogP4_exact hBridge19
theorem q11EdgeS000G017082F02LogP6_exact : (q11EdgeS000G017082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F02LogP6 := by
  have hBridge1 : q11EdgeS000G017082F02LogP6 = N3.frac (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161) (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625) := rfl
  have hBridge2 : q11EdgeS000G017082F02LogP5 = N3.frac (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449) (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625) := rfl
  have hBridge3 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hInt4 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge8 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge10 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge9.trans hBridge8
  have hInt11 : (704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2257750680856991768659264308966515682441336408734617015959641586916313708296512693113845250113165125638455570303449 : Int) * (74256623280234111296889 : Int) * (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 : Int) = (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161 : Int) * 704272960443609407487410461133349892143983988424861741603208348701340906717581292722299094840954826380261674147574697265625 * 3711489215166088564303225 := rfl
  have hBridge15 : (q11EdgeS000G017082F02LogP5 * (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161) (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161 : Int) * 2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 = (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161 : Int) * 2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 := rfl
  have hBridge19 : (q11EdgeS000G017082F02LogP5 * (q11EdgeS000G017082F02LogY ^ 2)) = q11EdgeS000G017082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02LogY ^ 2) 5 q11EdgeS000G017082F02LogP5 q11EdgeS000G017082F02LogP6 q11EdgeS000G017082F02LogP5_exact hBridge19
def q11EdgeS000G017082F02LogPositive : QI := ⟨((3497472209635 : Rat) / 1099511627776), ((1748736104839 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082F02LogPositive_exact : logPos q11EdgeS000G017082F02LogArgument q11EdgeS000G017082F02LogK = q11EdgeS000G017082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082F02LogArgument q11EdgeS000G017082F02LogK q11EdgeS000G017082F02LogDown q11EdgeS000G017082F02LogUp q11EdgeS000G017082F02LogY q11EdgeS000G017082F02LogH0 q11EdgeS000G017082F02LogP6 q11EdgeS000G017082F02LogPositive
    q11EdgeS000G017082F02LogDown_exact q11EdgeS000G017082F02LogUp_exact q11EdgeS000G017082F02LogY_exact q11EdgeS000G017082F02LogH0_exact q11EdgeS000G017082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02LogDown = N3.frac (827010942859) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082F02LogUp = N3.frac (206752735715) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082F02LogY = N3.frac (-272500684917) (1926522570635) := rfl
  have hBridge7 : q11EdgeS000G017082F02LogH0 = N3.frac (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068) (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125) := rfl
  have hBridge8 : q11EdgeS000G017082F02LogP6 = N3.frac (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161) (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (827010942859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827010942858 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926522570635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926522570634 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272500684917 : Int) * 1 < (0 : Int) * 1926522570635 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272500684916 rfl
  have hBridge16 : q11EdgeS000G017082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082F02LogY) = N3.frac (272500684917) (1926522570635) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272500684917) (1926522570635))
  have hInt18 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272500684917 : Int) * (54595079940089885840618554329943229789970511555204138135294636502860705906468398803853427167010893464655925398952973553387068 : Int) * (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) = (-14877196676772861218112896353847906119494082456025990497620467658626091989358746014666362441888243416718858802957141767971763295210453356 : Int) * 1926522570635 * 54229017954157924376530605507267941695086767108714354103447042850003249817253759539617030302753521631280148909363251689453125 := rfl
  have hBridge22 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0) = N3.frac (-14877196676772861218112896353847906119494082456025990497620467658626091989358746014666362441888243416718858802957141767971763295210453356) (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14877196676772861218112896353847906119494082456025990497620467658626091989358746014666362441888243416718858802957141767971763295210453356 : Int) * (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) = (-29754393353545722436225792707695812238988164912051980995240935317252183978717492029332724883776486833437717605914283535943526590420906712 : Int) * 1 * 104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) = N3.frac (-29754393353545722436225792707695812238988164912051980995240935317252183978717492029332724883776486833437717605914283535943526590420906712) (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5035740231810082032040387711779551057936320121858616237807933736443146888697496316586753607318690730544774815803600759720055638224539845579259503778768310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272500684917 : Int) * (167652941769089710259339353561780099397375209780846455401504047980501122826070549806853522315411612474194310426616593135387466560659670161 : Int) * (5035740231810082032040387711779551057936320121858616237807933736443146888697496316586753607318690730544774815803600759720055638224539845579259503778768310546875 : Int) = (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * 1926522570635 * 2613901497219549616439725232671593115667395733344468394748262049054530665346873846430716207407414873338891831012083313940818629429355720390869140625 := rfl
  have hBridge32 : ((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) = N3.frac (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637) (5035740231810082032040387711779551057936320121858616237807933736443146888697496316586753607318690730544774815803600759720055638224539845579259503778768310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926522570635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272500684917 : Int) * (-272500684917 : Int) * (3711489215166088564303225 : Int) = (74256623280234111296889 : Int) * 1926522570635 * 1926522570635 := rfl
  have hBridge37 : (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) = N3.frac (74256623280234111296889) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082F02LogY ^ 2) = (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogY) := pow_two q11EdgeS000G017082F02LogY
  have hBridge39 : (q11EdgeS000G017082F02LogY ^ 2) = N3.frac (74256623280234111296889) (3711489215166088564303225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711489215166088564303225 - (74256623280234111296889 : Int) * 1) * (3711489215166088564303225 : Int) = (3637232591885854453006336 : Int) * 1 * 3711489215166088564303225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2)) = N3.frac (3637232591885854453006336) (3711489215166088564303225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5035740231810082032040387711779551057936320121858616237807933736443146888697496316586753607318690730544774815803600759720055638224539845579259503778768310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711489215166088564303225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4934989012110281171322044924619094196696545117405426252894951977963728433306951465987136774077792943702222447871827620010219939741831531111711873433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637232591885854453006336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * 3711489215166088564303225 * (4934989012110281171322044924619094196696545117405426252894951977963728433306951465987136774077792943702222447871827620010219939741831531111711873433600000000000 : Int) = (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * 5035740231810082032040387711779551057936320121858616237807933736443146888697496316586753607318690730544774815803600759720055638224539845579259503778768310546875 * (3637232591885854453006336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))) = N3.frac (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637) (4934989012110281171322044924619094196696545117405426252894951977963728433306951465987136774077792943702222447871827620010219939741831531111711873433600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4934989012110281171322044924619094196696545117405426252894951977963728433306951465987136774077792943702222447871827620010219939741831531111711873433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * (2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 : Int) = (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * 1 * 4934989012110281171322044924619094196696545117405426252894951977963728433306951465987136774077792943702222447871827620010219939741831531111711873433600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2)))) = N3.frac (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637) (2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G017082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G017082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206752735715 : Int) * 1099511627776 - (827010942859 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G017082F02LogUp - q11EdgeS000G017082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827010942859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (827010942859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (827010942859 : Int) = (1 : Int) * 1099511627776 * (827010942859 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082F02LogUp - q11EdgeS000G017082F02LogDown) / q11EdgeS000G017082F02LogDown) = N3.frac (1) (827010942859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37999415393249165019179745919567025314563397404021782147291130230320708936463526288100953160399005666507112848613072674078693536012102789560181425438720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29754393353545722436225792707695812238988164912051980995240935317252183978717492029332724883776486833437717605914283535943526590420906712 : Int) * 2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 - (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * 104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375) * (37999415393249165019179745919567025314563397404021782147291130230320708936463526288100953160399005666507112848613072674078693536012102789560181425438720000000000 : Int) = (-10822364926434392228732671467737624402418125703152050360705562692921880212879970019973670450383815347779033115586117859844646399436319338057446427631631378081933 : Int) * 104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 * 2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) = N3.frac (-10822364926434392228732671467737624402418125703152050360705562692921880212879970019973670450383815347779033115586117859844646399436319338057446427631631378081933) (37999415393249165019179745919567025314563397404021782147291130230320708936463526288100953160399005666507112848613072674078693536012102789560181425438720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37999415393249165019179745919567025314563397404021782147291130230320708936463526288100953160399005666507112848613072674078693536012102789560181425438720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10822364926434392228732671467737624402418125703152050360705562692921880212879970019973670450383815347779033115586117859844646399436319338057446427631631378081933 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 37999415393249165019179745919567025314563397404021782147291130230320708936463526288100953160399005666507112848613072674078693536012102789560181425438720000000000) * (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 : Int) = (1180405989134275670639187936687419975867480853790043076049110858605853146363821789845174578588452006138665251804304505900964819359465589564047785086034540078278983660763 : Int) * 37999415393249165019179745919567025314563397404021782147291130230320708936463526288100953160399005666507112848613072674078693536012102789560181425438720000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogK : Rat) * L2.lo)) = N3.frac (1180405989134275670639187936687419975867480853790043076049110858605853146363821789845174578588452006138665251804304505900964819359465589564047785086034540078278983660763) (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29754393353545722436225792707695812238988164912051980995240935317252183978717492029332724883776486833437717605914283535943526590420906712 : Int) * 2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 + (45685541460426863705287055541517100559525083617317216564921547306634586630991767486130346891643608103993330578997536096350205147957194446211807661637 : Int) * 104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375) * (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 : Int) = (-54111824625136387758757620328073915458696995029593388926460962113611482779178123758695620059055003317582049929915616390057611438343665097501824193441538510517567 : Int) * 104473427072055893056629671784614923210143857919651943977296457705977257556039806804381155342285406811892911102712083265767741092333984375 * 2467494506055140585661022462309547098348272558702713126447475988981864216653475732993568387038896471851111223935913810005109969870915765555855936716800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) = N3.frac (-54111824625136387758757620328073915458696995029593388926460962113611482779178123758695620059055003317582049929915616390057611438343665097501824193441538510517567) (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827010942859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-54111824625136387758757620328073915458696995029593388926460962113611482779178123758695620059055003317582049929915616390057611438343665097501824193441538510517567 : Int) * 827010942859 + (1 : Int) * 189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000) * (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 : Int) = (-54111824624906648263038953526838818925552349883409135893388232157727802803578088172175064612015527947744578437740186923412934986744048419448258866491138510517567 : Int) * 189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 * 827010942859 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogUp - q11EdgeS000G017082F02LogDown) / q11EdgeS000G017082F02LogDown)) = N3.frac (-54111824624906648263038953526838818925552349883409135893388232157727802803578088172175064612015527947744578437740186923412934986744048419448258866491138510517567) (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54111824624906648263038953526838818925552349883409135893388232157727802803578088172175064612015527947744578437740186923412934986744048419448258866491138510517567 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000) * (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 : Int) = (1180405989148465734861012915587186640344078065275082707969039894234724519048399993328477909376176882990917421666023993239779223327537611219694153465072276308027230800677 : Int) * 189997076966245825095898729597835126572816987020108910736455651151603544682317631440504765801995028332535564243065363370393467680060513947800907127193600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogUp - q11EdgeS000G017082F02LogDown) / q11EdgeS000G017082F02LogDown)) + ((q11EdgeS000G017082F02LogK : Rat) * L2.hi)) = N3.frac (1180405989148465734861012915587186640344078065275082707969039894234724519048399993328477909376176882990917421666023993239779223327537611219694153465072276308027230800677) (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497472209635 : Int) * 371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 ≤ (1180405989134275670639187936687419975867480853790043076049110858605853146363821789845174578588452006138665251804304505900964819359465589564047785086034540078278983660763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100115938999247425698836016522721528322829668024395740187669019142378412909454935863907459565658517274235761772022181368614798133167724886963935900035785496433512153088 rfl
  have hInt115 : (1180405989134275670639187936687419975867480853790043076049110858605853146363821789845174578588452006138665251804304505900964819359465589564047785086034540078278983660763 : Int) * 1099511627776 < ((3497472209635 : Int)+1) * 371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270972101950451451441591189723050203264703509749254476094470924513097260298196688043328411141363022437747762140214856464184943429450466417334710832764214503566487846911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogK : Rat) * L2.lo))) = N3.frac (3497472209635) 1099511627776 := root129_rdn_cert (3497472209635 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497472209678 : Int)-1) * 371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 < (1180405989148465734861012915587186640344078065275082707969039894234724519048399993328477909376176882990917421666023993239779223327537611219694153465072276308027230800677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116558829896655881260192159445743859064884165684148715044054187760523662084685203733956557339680185658170111658114325281127715506064727965136691623060112986012072804351 rfl
  have hInt119 : (1180405989148465734861012915587186640344078065275082707969039894234724519048399993328477909376176882990917421666023993239779223327537611219694153465072276308027230800677 : Int) * 1099511627776 ≤ (3497472209678 : Int) * 371088040949698877140427206245771731587533177773650216282139943655475673207651623907235870707021539711983523912237037832799741562618191304298646732800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254529211053042995880235046800027872522649012089501501238085755894952011122966420173279313367341354053813412254122712551672026056553463339161955109739887013987927195648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogUp - q11EdgeS000G017082F02LogDown) / q11EdgeS000G017082F02LogDown)) + ((q11EdgeS000G017082F02LogK : Rat) * L2.hi))) = N3.frac (3497472209678) 1099511627776 := root129_rup_cert (3497472209678 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082F02LogPositive.lo = N3.frac (3497472209635) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082F02LogPositive.hi = N3.frac (1748736104839) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497472209635 : Int) * 1099511627776 = (3497472209635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogK : Rat) * L2.lo))) = q11EdgeS000G017082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497472209678 : Int) * 549755813888 = (1748736104839 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082F02LogY * q11EdgeS000G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082F02LogY) * q11EdgeS000G017082F02LogP6) / ((1 : Rat) - (q11EdgeS000G017082F02LogY ^ 2))))) + ((q11EdgeS000G017082F02LogUp - q11EdgeS000G017082F02LogDown) / q11EdgeS000G017082F02LogDown)) + ((q11EdgeS000G017082F02LogK : Rat) * L2.hi))) = q11EdgeS000G017082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082F02LogValue : QI := ⟨((3497472209635 : Rat) / 1099511627776), ((1748736104839 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082F02LogValue_exact : logI q11EdgeS000G017082F02LogArgument = q11EdgeS000G017082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082F02LogArgument q11EdgeS000G017082F02LogK q11EdgeS000G017082F02LogPositive q11EdgeS000G017082F02LogValue q11EdgeS000G017082F02LogK_exact q11EdgeS000G017082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02LogArgument = N3.frac (37621657266770522203952303647107598790500121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (37621657266770522203952303647107598790500121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37621657266770522203952303647107598790500120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F02LogPositive.lo = N3.frac (3497472209635) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082F02LogPositive.hi = N3.frac (1748736104839) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G017082F02LogValue.lo = N3.frac (3497472209635) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082F02LogValue.hi = N3.frac (1748736104839) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497472209635 : Int) * 1099511627776 = (3497472209635 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082F02LogPositive.lo = q11EdgeS000G017082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748736104839 : Int) * 549755813888 = (1748736104839 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G017082F02LogPositive.hi = q11EdgeS000G017082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082F02AtanMagnitude : Rat := ((6133529235566532249989 : Rat) / 38423732525000000000)
def q11EdgeS000G017082F02AtanReduced : Rat := ((38423732525000000000 : Rat) / 6133529235566532249989)
def q11EdgeS000G017082F02AtanRatio : Rat := ((38423732525000000000 : Rat) / 6133529235566532249989)
def q11EdgeS000G017082F02AtanDown : Rat := ((6887933369 : Rat) / 1099511627776)
def q11EdgeS000G017082F02AtanUp : Rat := ((3443966685 : Rat) / 549755813888)
def q11EdgeS000G017082F02AtanIndex : Nat := 0
theorem q11EdgeS000G017082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082F02AtanArgument = q11EdgeS000G017082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082F02AtanArgument = N3.frac (6133529235566532249989) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (6133529235566532249989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133529235566532249989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082F02AtanMagnitude = N3.frac (6133529235566532249989) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133529235566532249989 : Int) * 38423732525000000000 = (6133529235566532249989 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082F02AtanArgument = q11EdgeS000G017082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082F02AtanMagnitude = q11EdgeS000G017082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G017082F02AtanMagnitude = N3.frac (6133529235566532249989) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (6133529235566532249989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095105503041532249988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (6133529235566532249989 : Int) = (38423732525000000000 : Int) * 1 * (6133529235566532249989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082F02AtanMagnitude) = N3.frac (38423732525000000000) (6133529235566532249989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082F02AtanReduced = N3.frac (38423732525000000000) (6133529235566532249989) := rfl
  have hInt14 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 6133529235566532249989 = (38423732525000000000 : Int) * 6133529235566532249989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082F02AtanMagnitude) = q11EdgeS000G017082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082F02AtanIndex_exact : atIdx q11EdgeS000G017082F02AtanReduced = q11EdgeS000G017082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G017082F02AtanReduced = N3.frac (38423732525000000000) (6133529235566532249989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133529235566532249989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133529235566532249988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 6133529235566532249989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5826139375366532249988 rfl
  have hBridge13 : q11EdgeS000G017082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082F02AtanIndex]
theorem q11EdgeS000G017082F02AtanRatio_exact : (q11EdgeS000G017082F02AtanReduced - (q11EdgeS000G017082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082F02AtanReduced * ((q11EdgeS000G017082F02AtanIndex : Rat) / 4)) = q11EdgeS000G017082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G017082F02AtanReduced = N3.frac (38423732525000000000) (6133529235566532249989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 6133529235566532249989) * (6133529235566532249989 : Int) = (38423732525000000000 : Int) * 6133529235566532249989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082F02AtanReduced - ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (6133529235566532249989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133529235566532249989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082F02AtanReduced * ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082F02AtanReduced * ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (6133529235566532249989 : Int) = (38423732525000000000 : Int) * 6133529235566532249989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F02AtanReduced - ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F02AtanReduced * ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (6133529235566532249989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082F02AtanRatio = N3.frac (38423732525000000000) (6133529235566532249989) := rfl
  have hInt35 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133529235566532249989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 6133529235566532249989 = (38423732525000000000 : Int) * 6133529235566532249989 := rfl
  have hBridge38 : ((q11EdgeS000G017082F02AtanReduced - ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F02AtanReduced * ((q11EdgeS000G017082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082F02AtanDown_exact : rdn q11EdgeS000G017082F02AtanRatio = q11EdgeS000G017082F02AtanDown := by
  have hBridge1 : q11EdgeS000G017082F02AtanRatio = N3.frac (38423732525000000000) (6133529235566532249989) := rfl
  have hInt2 : 0 < (6133529235566532249989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6887933369 : Int) * 6133529235566532249989 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2396605510086117017059 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((6887933369 : Int)+1) * 6133529235566532249989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3736923725480415232929 rfl
  have hBridge5 : (rdn q11EdgeS000G017082F02AtanRatio) = N3.frac (6887933369) 1099511627776 := root129_rdn_cert (6887933369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6887933369 : Int) * 1099511627776 = (6887933369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082F02AtanRatio) = q11EdgeS000G017082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082F02AtanUp_exact : rup q11EdgeS000G017082F02AtanRatio = q11EdgeS000G017082F02AtanUp := by
  have hBridge1 : q11EdgeS000G017082F02AtanRatio = N3.frac (38423732525000000000) (6133529235566532249989) := rfl
  have hInt2 : 0 < (6133529235566532249989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6887933370 : Int)-1) * 6133529235566532249989 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2396605510086117017058 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (6887933370 : Int) * 6133529235566532249989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3736923725480415232930 rfl
  have hBridge5 : (rup q11EdgeS000G017082F02AtanRatio) = N3.frac (6887933370) 1099511627776 := root129_rup_cert (6887933370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F02AtanUp = N3.frac (3443966685) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6887933370 : Int) * 549755813888 = (3443966685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082F02AtanRatio) = q11EdgeS000G017082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082F02AtanH0 : Rat := ((8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G017082F02AtanH1 : Rat := ((2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G017082F02AtanH2 : Rat := ((1224390694165112642897235072587168356672518602276360300122581021992232815893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G017082F02AtanH3 : Rat := ((144684245839074564481880326422068129886504379383775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G017082F02AtanH4 : Rat := ((13297757023126058868556487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F02AtanP1 : Rat := ((47443626095783690161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082F02AtanP2 : Rat := ((2250897657116527154971242872858448205921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082F02AtanP3 : Rat := ((106790746824112036532669941299170125821040028913203389643281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082F02AtanP4 : Rat := ((5066540262812671049216871547635751971304135200857091944368852212472983619458241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082F02AtanP5 : Rat := ((240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082F02AtanP6 : Rat := ((11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082F02AtanH6_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 6 0 = q11EdgeS000G017082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082F02AtanH5_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 5 1 = q11EdgeS000G017082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47443626095783690161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH6)) = q11EdgeS000G017082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F02AtanDown ^ 2) 5 0 q11EdgeS000G017082F02AtanH6 q11EdgeS000G017082F02AtanH5 q11EdgeS000G017082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a5ce8b76eef23f8 : q11EdgeS000G017082F02AtanH4 = N3.frac (13297757023126058868556487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanH4_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 4 2 = q11EdgeS000G017082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH4 = N3.frac (13297757023126058868556487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a5ce8b76eef23f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47443626095783690161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-47443626095783690161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH5) = N3.frac (-47443626095783690161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-47443626095783690161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297757023126058868556487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH5)) = N3.frac (13297757023126058868556487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297757023126058868556487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297757023126058868556487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH5)) = q11EdgeS000G017082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F02AtanDown ^ 2) 4 1 q11EdgeS000G017082F02AtanH5 q11EdgeS000G017082F02AtanH4 q11EdgeS000G017082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7c39a8e956c9afd : q11EdgeS000G017082F02AtanH3 = N3.frac (144684245839074564481880326422068129886504379383775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanH3_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 3 3 = q11EdgeS000G017082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH3 = N3.frac (144684245839074564481880326422068129886504379383775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7c39a8e956c9afd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F02AtanH4 = N3.frac (13297757023126058868556487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a5ce8b76eef23f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47443626095783690161 : Int) * (13297757023126058868556487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-630893812117774326353145263412722776134624407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH4) = N3.frac (-630893812117774326353145263412722776134624407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-630893812117774326353145263412722776134624407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684245839074564481880326422068129886504379383775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH4)) = N3.frac (144684245839074564481880326422068129886504379383775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684245839074564481880326422068129886504379383775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684245839074564481880326422068129886504379383775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH4)) = q11EdgeS000G017082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F02AtanDown ^ 2) 3 2 q11EdgeS000G017082F02AtanH4 q11EdgeS000G017082F02AtanH3 q11EdgeS000G017082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54c60b2cc04cea6c : q11EdgeS000G017082F02AtanH2 = N3.frac (1224390694165112642897235072587168356672518602276360300122581021992232815893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanH2_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 2 4 = q11EdgeS000G017082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH2 = N3.frac (1224390694165112642897235072587168356672518602276360300122581021992232815893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54c60b2cc04cea6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F02AtanH3 = N3.frac (144684245839074564481880326422068129886504379383775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7c39a8e956c9afd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47443626095783690161 : Int) * (144684245839074564481880326422068129886504379383775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-6864345261539500798019085534834959185547651688727571138415100710537775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH3) = N3.frac (-6864345261539500798019085534834959185547651688727571138415100710537775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-6864345261539500798019085534834959185547651688727571138415100710537775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224390694165112642897235072587168356672518602276360300122581021992232815893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH3)) = N3.frac (1224390694165112642897235072587168356672518602276360300122581021992232815893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224390694165112642897235072587168356672518602276360300122581021992232815893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224390694165112642897235072587168356672518602276360300122581021992232815893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH3)) = q11EdgeS000G017082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F02AtanDown ^ 2) 2 3 q11EdgeS000G017082F02AtanH3 q11EdgeS000G017082F02AtanH2 q11EdgeS000G017082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e41e147d2f2f64ee : q11EdgeS000G017082F02AtanH1 = N3.frac (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanH1_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 1 5 = q11EdgeS000G017082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH1 = N3.frac (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e41e147d2f2f64ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F02AtanH2 = N3.frac (1224390694165112642897235072587168356672518602276360300122581021992232815893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54c60b2cc04cea6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47443626095783690161 : Int) * (1224390694165112642897235072587168356672518602276360300122581021992232815893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-58089534289126645363410837180841069469277255584306445464211172443839539552277103004071668528773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH2) = N3.frac (-58089534289126645363410837180841069469277255584306445464211172443839539552277103004071668528773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-58089534289126645363410837180841069469277255584306445464211172443839539552277103004071668528773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH2)) = N3.frac (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH2)) = q11EdgeS000G017082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F02AtanDown ^ 2) 1 4 q11EdgeS000G017082F02AtanH2 q11EdgeS000G017082F02AtanH1 q11EdgeS000G017082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7d2fe21a79040743 : q11EdgeS000G017082F02AtanH0 = N3.frac (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanH0_exact : hsum (-q11EdgeS000G017082F02AtanDown ^ 2) 0 6 = q11EdgeS000G017082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge8 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (-47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F02AtanH0 = N3.frac (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d2fe21a79040743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F02AtanH1 = N3.frac (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e41e147d2f2f64ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47443626095783690161 : Int) * (2467006936954362018520886659788651851296654446066349642843368845862219943737087558173517138743216507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-117043754692567358749584292454833188805320535258906859198196687541541063125910466425785637351743502688137880847028687627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH1) = N3.frac (-117043754692567358749584292454833188805320535258906859198196687541541063125910466425785637351743502688137880847028687627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-117043754692567358749584292454833188805320535258906859198196687541541063125910466425785637351743502688137880847028687627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH1)) = N3.frac (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F02AtanDown ^ 2)) * q11EdgeS000G017082F02AtanH1)) = q11EdgeS000G017082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F02AtanDown ^ 2) 0 5 q11EdgeS000G017082F02AtanH1 q11EdgeS000G017082F02AtanH0 q11EdgeS000G017082F02AtanH1_exact hBridge33
theorem q11EdgeS000G017082F02AtanP0_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe1c1b7490a68679 : q11EdgeS000G017082F02AtanP1 = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanP1_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP1 = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe1c1b7490a68679
  have hBridge2 : q11EdgeS000G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge10 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47443626095783690161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02AtanP0 * (q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47443626095783690161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (47443626095783690161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F02AtanP0 * (q11EdgeS000G017082F02AtanDown ^ 2)) = q11EdgeS000G017082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02AtanDown ^ 2) 0 q11EdgeS000G017082F02AtanP0 q11EdgeS000G017082F02AtanP1 q11EdgeS000G017082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_59eaf1121b8dfff2 : q11EdgeS000G017082F02AtanP2 = N3.frac (2250897657116527154971242872858448205921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanP2_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP2 = N3.frac (2250897657116527154971242872858448205921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59eaf1121b8dfff2
  have hBridge2 : q11EdgeS000G017082F02AtanP1 = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe1c1b7490a68679
  have hBridge3 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge10 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47443626095783690161 : Int) * (47443626095783690161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2250897657116527154971242872858448205921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02AtanP1 * (q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (2250897657116527154971242872858448205921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2250897657116527154971242872858448205921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2250897657116527154971242872858448205921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F02AtanP1 * (q11EdgeS000G017082F02AtanDown ^ 2)) = q11EdgeS000G017082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02AtanDown ^ 2) 1 q11EdgeS000G017082F02AtanP1 q11EdgeS000G017082F02AtanP2 q11EdgeS000G017082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5c256aee697b4647 : q11EdgeS000G017082F02AtanP3 = N3.frac (106790746824112036532669941299170125821040028913203389643281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanP3_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP3 = N3.frac (106790746824112036532669941299170125821040028913203389643281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c256aee697b4647
  have hBridge2 : q11EdgeS000G017082F02AtanP2 = N3.frac (2250897657116527154971242872858448205921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59eaf1121b8dfff2
  have hBridge3 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge10 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2250897657116527154971242872858448205921 : Int) * (47443626095783690161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106790746824112036532669941299170125821040028913203389643281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02AtanP2 * (q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (106790746824112036532669941299170125821040028913203389643281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106790746824112036532669941299170125821040028913203389643281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106790746824112036532669941299170125821040028913203389643281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F02AtanP2 * (q11EdgeS000G017082F02AtanDown ^ 2)) = q11EdgeS000G017082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02AtanDown ^ 2) 2 q11EdgeS000G017082F02AtanP2 q11EdgeS000G017082F02AtanP3 q11EdgeS000G017082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8d6fd156f68d2b75 : q11EdgeS000G017082F02AtanP4 = N3.frac (5066540262812671049216871547635751971304135200857091944368852212472983619458241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanP4_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP4 = N3.frac (5066540262812671049216871547635751971304135200857091944368852212472983619458241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d6fd156f68d2b75
  have hBridge2 : q11EdgeS000G017082F02AtanP3 = N3.frac (106790746824112036532669941299170125821040028913203389643281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c256aee697b4647
  have hBridge3 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge10 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106790746824112036532669941299170125821040028913203389643281 : Int) * (47443626095783690161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5066540262812671049216871547635751971304135200857091944368852212472983619458241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02AtanP3 * (q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (5066540262812671049216871547635751971304135200857091944368852212472983619458241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5066540262812671049216871547635751971304135200857091944368852212472983619458241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5066540262812671049216871547635751971304135200857091944368852212472983619458241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F02AtanP3 * (q11EdgeS000G017082F02AtanDown ^ 2)) = q11EdgeS000G017082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02AtanDown ^ 2) 3 q11EdgeS000G017082F02AtanP3 q11EdgeS000G017082F02AtanP4 q11EdgeS000G017082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e43b3d76a676784 : q11EdgeS000G017082F02AtanP5 = N3.frac (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanP5_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP5 = N3.frac (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e43b3d76a676784
  have hBridge2 : q11EdgeS000G017082F02AtanP4 = N3.frac (5066540262812671049216871547635751971304135200857091944368852212472983619458241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d6fd156f68d2b75
  have hBridge3 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge10 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5066540262812671049216871547635751971304135200857091944368852212472983619458241 : Int) * (47443626095783690161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02AtanP4 * (q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F02AtanP4 * (q11EdgeS000G017082F02AtanDown ^ 2)) = q11EdgeS000G017082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02AtanDown ^ 2) 4 q11EdgeS000G017082F02AtanP4 q11EdgeS000G017082F02AtanP5 q11EdgeS000G017082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad5ddae474a3afe4 : q11EdgeS000G017082F02AtanP6 = N3.frac (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanP6_exact : (q11EdgeS000G017082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G017082F02AtanP6 = N3.frac (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad5ddae474a3afe4
  have hBridge2 : q11EdgeS000G017082F02AtanP5 = N3.frac (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e43b3d76a676784
  have hBridge3 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6887933369 : Int) * (6887933369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47443626095783690161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F02AtanDown ^ 2) = (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanDown) := pow_two q11EdgeS000G017082F02AtanDown
  have hBridge10 : (q11EdgeS000G017082F02AtanDown ^ 2) = N3.frac (47443626095783690161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240375041828117996041553240759075406767795541628538998833197826856755958964414711211282486622066801 : Int) * (47443626095783690161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F02AtanP5 * (q11EdgeS000G017082F02AtanDown ^ 2)) = N3.frac (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F02AtanP5 * (q11EdgeS000G017082F02AtanDown ^ 2)) = q11EdgeS000G017082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F02AtanDown ^ 2) 5 q11EdgeS000G017082F02AtanP5 q11EdgeS000G017082F02AtanP6 q11EdgeS000G017082F02AtanP5_exact hBridge19
def q11EdgeS000G017082F02AtanSeries : QI := ⟨((968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Rat) / (45045 * 2 ^ 520)), ((968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082F02AtanShifted : QI := ⟨((968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Rat) / (45045 * 2 ^ 520)), ((968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G017082F02AtanPositive : QI := ⟨((4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G017082F02AtanValue : QI := ⟨((1720220982911 : Rat) / 1099511627776), ((1720220982913 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_686e44eabdda4d6b : q11EdgeS000G017082F02AtanSeries.lo = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b3cc3e7d8526e64 : q11EdgeS000G017082F02AtanSeries.hi = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanSeries_exact : atser q11EdgeS000G017082F02AtanRatio = q11EdgeS000G017082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082F02AtanRatio q11EdgeS000G017082F02AtanDown q11EdgeS000G017082F02AtanUp q11EdgeS000G017082F02AtanH0 q11EdgeS000G017082F02AtanP6 q11EdgeS000G017082F02AtanSeries
    q11EdgeS000G017082F02AtanDown_exact q11EdgeS000G017082F02AtanUp_exact q11EdgeS000G017082F02AtanH0_exact q11EdgeS000G017082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02AtanDown = N3.frac (6887933369) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082F02AtanUp = N3.frac (3443966685) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082F02AtanH0 = N3.frac (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d2fe21a79040743
  have hBridge7 : q11EdgeS000G017082F02AtanP6 = N3.frac (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad5ddae474a3afe4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6887933369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6887933369 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6887933369 : Int) * (8947378783816445695799010346697981311363625251618000565099036473725802469225228828925295363478325842422716353004723035860213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (61628948890131933479070426484197284439479893263430647333406510117124046584079049227415334342283344478278463771483215213304544742147597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanH0) = N3.frac (61628948890131933479070426484197284439479893263430647333406510117124046584079049227415334342283344478278463771483215213304544742147597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6887933369 : Int) * (11404263607251595016966801564253889798541875732173405819401830900748846458845076170644022399019115359714099972428444961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) = N3.frac (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) / (13 : Rat)) = N3.frac (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((61628948890131933479070426484197284439479893263430647333406510117124046584079049227415334342283344478278463771483215213304544742147597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanH0) - ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) / (13 : Rat))) = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((61628948890131933479070426484197284439479893263430647333406510117124046584079049227415334342283344478278463771483215213304544742147597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (78551807849260571695839753659625765131425273399488508837836658680963306612136485357125700102587197555035187499891866011651803609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (968562758136880903016665142598442958695389497846722018626486534789149741066244135494774064400119211602416929244263293811861108161105965187691594064707592473121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanH0) + ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) / (13 : Rat))) = N3.frac (968562758136880903016665142598442958695389497846722018626486534789149741066244135494774064400119211602416929244263293811861108161105965187691594064707592473121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3443966685 : Int) * 1099511627776 - (6887933369 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082F02AtanUp - q11EdgeS000G017082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((968562758136880903016665142598442958695389497846722018626486534789149741066244135494774064400119211602416929244263293811861108161105965187691594064707592473121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanH0) + ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F02AtanUp - q11EdgeS000G017082F02AtanDown)) = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082F02AtanSeries.lo = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_686e44eabdda4d6b
  have hBridge52 : q11EdgeS000G017082F02AtanSeries.hi = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b3cc3e7d8526e64
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanH0) - ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) / (13 : Rat))) = q11EdgeS000G017082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanH0) + ((q11EdgeS000G017082F02AtanDown * q11EdgeS000G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F02AtanUp - q11EdgeS000G017082F02AtanDown)) = q11EdgeS000G017082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a879fa228a74b5d2 : q11EdgeS000G017082F02AtanShifted.lo = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be8b302d142348cf : q11EdgeS000G017082F02AtanShifted.hi = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanShifted_exact : atanS q11EdgeS000G017082F02AtanReduced = q11EdgeS000G017082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082F02AtanReduced q11EdgeS000G017082F02AtanRatio q11EdgeS000G017082F02AtanIndex q11EdgeS000G017082F02AtanSeries q11EdgeS000G017082F02AtanShifted
    q11EdgeS000G017082F02AtanIndex_exact q11EdgeS000G017082F02AtanRatio_exact q11EdgeS000G017082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02AtanSeries.lo = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_686e44eabdda4d6b
  have hBridge5 : q11EdgeS000G017082F02AtanSeries.hi = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b3cc3e7d8526e64
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082F02AtanSeries.lo) = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082F02AtanSeries.hi) = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082F02AtanShifted.lo = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a879fa228a74b5d2
  have hBridge17 : q11EdgeS000G017082F02AtanShifted.hi = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be8b302d142348cf
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082F02AtanSeries.lo) = q11EdgeS000G017082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082F02AtanSeries.hi) = q11EdgeS000G017082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1c3acb8a936d2fb3 : q11EdgeS000G017082F02AtanPositive.lo = N3.frac (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_744f85451aafcdc0 : q11EdgeS000G017082F02AtanPositive.hi = N3.frac (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F02AtanPositive_exact : atanP q11EdgeS000G017082F02AtanMagnitude = q11EdgeS000G017082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082F02AtanMagnitude q11EdgeS000G017082F02AtanReduced q11EdgeS000G017082F02AtanShifted q11EdgeS000G017082F02AtanPositive
    q11EdgeS000G017082F02AtanReduced_exact q11EdgeS000G017082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02AtanMagnitude = N3.frac (6133529235566532249989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (6133529235566532249989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095105503041532249988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082F02AtanShifted.lo = N3.frac (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a879fa228a74b5d2
  have hBridge24 : q11EdgeS000G017082F02AtanShifted.hi = N3.frac (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be8b302d142348cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (968562758277500066465649012661027005911422674089167621962830160279600466312569005469910406758438400014911925085157697924224869489431419252165134876329433451041 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F02AtanShifted.hi) = N3.frac (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (968562758136880903016665142054078930300013735994552525765279982428372596407788769248566019741043496780311085719382192100931829104712115813440962603960593462751 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F02AtanShifted.lo) = N3.frac (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082F02AtanPositive.lo = N3.frac (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c3acb8a936d2fb3
  have hBridge46 : q11EdgeS000G017082F02AtanPositive.hi = N3.frac (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_744f85451aafcdc0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F02AtanShifted.hi) = q11EdgeS000G017082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F02AtanShifted.lo) = q11EdgeS000G017082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082F02AtanValue_exact : atanI q11EdgeS000G017082F02AtanArgument = q11EdgeS000G017082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082F02AtanArgument q11EdgeS000G017082F02AtanMagnitude q11EdgeS000G017082F02AtanPositive q11EdgeS000G017082F02AtanValue
    q11EdgeS000G017082F02AtanMagnitude_exact q11EdgeS000G017082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02AtanArgument = N3.frac (6133529235566532249989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (6133529235566532249989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133529235566532249989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F02AtanPositive.lo = N3.frac (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c3acb8a936d2fb3
  have hBridge10 : q11EdgeS000G017082F02AtanPositive.hi = N3.frac (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_744f85451aafcdc0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720220982911 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227382839993585529558504280547704737213306249247797475914099778868157350350787897326335382893010005211173156914602229273558395403241187983169262470088505280112748749737951232 rfl
  have hInt13 : (4613800727164162449302057390340134687763613638857377445252887005795499068915390170963045225055601737875175942800332839304328541351501636457134767783854522767085026396380374307 : Int) * 1099511627776 < ((1720220982911 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2721614758660048681136378317324279339018666570032399592931397414649649586830183409168002643283397049966060656815916638698645431018946962618574408035180333119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G017082F02AtanPositive.lo) = N3.frac (1720220982911) 1099511627776 := root129_rdn_cert (1720220982911 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720220982913 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227382856205871290990507874417952000708520038799288448391971662657730014154482735762808607280794161254068771892844817149259033098319098232433425515354252985878453218101428223 rfl
  have hInt17 : (4613800727166844547008318946910348126982894038977753431159055074883264111226490448911784779818590084841046849380299642986573296548097637921300065714495447803317659849004374749 : Int) * 1099511627776 ≤ (1720220982913 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2721614742447762919704374723454032075523452780480908620453525530860076923026488570731529418895612893923165041837674050822944793323869052369310244989914585414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G017082F02AtanPositive.hi) = N3.frac (1720220982913) 1099511627776 := root129_rup_cert (1720220982913 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082F02AtanValue.lo = N3.frac (1720220982911) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082F02AtanValue.hi = N3.frac (1720220982913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720220982911 : Int) * 1099511627776 = (1720220982911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082F02AtanPositive.lo) = q11EdgeS000G017082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720220982913 : Int) * 1099511627776 = (1720220982913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082F02AtanPositive.hi) = q11EdgeS000G017082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082F02 : EV := ⟨⟨((1618962142899 : Rat) / 549755813888), ((3237924285905 : Rat) / 1099511627776)⟩, ⟨((3497472209635 : Rat) / 2199023255552), ((1748736104839 : Rat) / 1099511627776)⟩, ⟨((1720220982911 : Rat) / 1099511627776), ((1720220982913 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082F02AtU_exact : edge q11EdgeS000G017082F02U q11EdgeS000G017082Y = q11EdgeS000G017082F02 := by
  refine q11Edge082_exact q11EdgeS000G017082F02U q11EdgeS000G017082Y q11EdgeS000G017082F02LogArgument q11EdgeS000G017082F02AtanArgument q11EdgeS000G017082F02LogValue q11EdgeS000G017082F02AtanValue q11EdgeS000G017082F02
    q11EdgeS000G017082F02LogArgument_exact q11EdgeS000G017082F02AtanArgument_exact q11EdgeS000G017082F02LogValue_exact q11EdgeS000G017082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F02U = N3.frac (6133529235566532249989) (1250225225792208805000) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (1250225225792208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250225225792208804999 rfl
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (6133529235566532249989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133529235566532249989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082F02LogValue.lo = N3.frac (3497472209635) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082F02LogValue.hi = N3.frac (1748736104839) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497472209635 : Int) * (2199023255552 : Int) = (3497472209635 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) = N3.frac (3497472209635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748736104839 : Int) * (1099511627776 : Int) = (1748736104839 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) = N3.frac (1748736104839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082F02AtanValue.lo = N3.frac (1720220982911) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082F02AtanValue.hi = N3.frac (1720220982913) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497472209635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298448954083 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298448954083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133529235566532249989 : Int) * (1298448954083 : Int) * (2749274346194817284648059535360000 : Int) = (7964074620758866323957505738255087 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) - (1 : Rat))) = N3.frac (7964074620758866323957505738255087) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (252690656819376588662505472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1720220982911 : Int) * (252690656819376588662505472 : Int) = (12150240980011922772109375 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.lo) = N3.frac (12150240980011922772109375) (252690656819376588662505472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (252690656819376588662505472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7964074620758866323957505738255087 : Int) * 252690656819376588662505472 + (12150240980011922772109375 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (8096269242621396043718055738255087 : Int) * 2749274346194817284648059535360000 * 252690656819376588662505472 := rfl
  have hBridge57 : ((q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.lo)) = N3.frac (8096269242621396043718055738255087) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748736104839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649224477063 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) - (1 : Rat)) = N3.frac (649224477063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133529235566532249989 : Int) * (649224477063 : Int) * (1374637173097408642324029767680000 : Int) = (3982037310511304040543433312502307 : Int) * 1250225225792208805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) - (1 : Rat))) = N3.frac (3982037310511304040543433312502307) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1720220982913 : Int) * (4295741165929402007262593024 : Int) = (206554096660442835454140625 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.hi) = N3.frac (206554096660442835454140625) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3982037310511304040543433312502307 : Int) * 4295741165929402007262593024 + (206554096660442835454140625 : Int) * 1374637173097408642324029767680000) * (1374637173097408642324029767680000 : Int) = (4048134621442645747888758312502307 : Int) * 1374637173097408642324029767680000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.hi)) = N3.frac (4048134621442645747888758312502307) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3237924285798 : Int) * 2749274346194817284648059535360000 ≤ (8096269242621396043718055738255087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1796685950832083153636374465216512 rfl
  have hInt80 : (8096269242621396043718055738255087 : Int) * 1099511627776 < ((3237924285798 : Int)+1) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952588395362734131011685070143487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.lo))) = N3.frac (3237924285798) 1099511627776 := root129_rdn_cert (3237924285798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374637173097408642324029767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3237924285905 : Int)-1) * 1374637173097408642324029767680000 < (4048134621442645747888758312502307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264861655381331055959442542559231 rfl
  have hInt84 : (4048134621442645747888758312502307 : Int) * 1099511627776 ≤ (3237924285905 : Int) * 1374637173097408642324029767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1109775517716077586364587225120768 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.hi))) = N3.frac (3237924285905) 1099511627776 := root129_rup_cert (3237924285905 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082F02.g.lo = N3.frac (1618962142899) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3237924285798 : Int) * 549755813888 = (1618962142899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.lo))) = q11EdgeS000G017082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082F02.g.hi = N3.frac (3237924285905) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3237924285905 : Int) * 1099511627776 = (3237924285905 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F02AtanValue.hi))) = q11EdgeS000G017082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082F02.l.lo = N3.frac (3497472209635) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497472209635 : Int) * 2199023255552 = (3497472209635 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.lo) = q11EdgeS000G017082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082F02.l.hi = N3.frac (1748736104839) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748736104839 : Int) * 1099511627776 = (1748736104839 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F02LogValue.hi) = q11EdgeS000G017082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082F02.a.lo = N3.frac (1720220982911) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720220982911 : Int) * 1099511627776 = (1720220982911 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082F02AtanValue.lo = q11EdgeS000G017082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082F02.a.hi = N3.frac (1720220982913) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720220982913 : Int) * 1099511627776 = (1720220982913 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082F02AtanValue.hi = q11EdgeS000G017082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082F02_exact : edge (q11EdgeS000G017082X + frequencyEdge 2) q11EdgeS000G017082Y = q11EdgeS000G017082F02 := by
  rw [q11EdgeS000G017082F02U_exact]
  exact q11EdgeS000G017082F02AtU_exact

end Li2Lean.P0.Q11Data
end
