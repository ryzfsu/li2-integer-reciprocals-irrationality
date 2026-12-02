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
def q11EdgeS000G017082F03U : Rat := ((7383754461358741054989 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082F03LogArgument : Rat := ((54521306328856264994242070256392620721790121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082F03AtanArgument : Rat := ((7383754461358741054989 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082F03U_exact : q11EdgeS000G017082X + frequencyEdge 3 = q11EdgeS000G017082F03U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 2 + (7 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (7383754461358741054989 : Int) * 1250225225792208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G017082X + frequencyEdge 3) = N3.frac (7383754461358741054989) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082F03U = N3.frac (7383754461358741054989) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7383754461358741054989 : Int) * 1250225225792208805000 = (7383754461358741054989 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X + frequencyEdge 3) = q11EdgeS000G017082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082F03LogArgument_exact : q11EdgeS000G017082F03U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082F03LogArgument := by
  have hBridge1 : q11EdgeS000G017082F03U = N3.frac (7383754461358741054989) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7383754461358741054989 : Int) * (7383754461358741054989 : Int) * (1563063115207179488583807040719528025000000 : Int) = (54519829945635112251366445256392620721790121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082F03U * q11EdgeS000G017082F03U) = N3.frac (54519829945635112251366445256392620721790121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03U ^ 2) = (q11EdgeS000G017082F03U * q11EdgeS000G017082F03U) := pow_two q11EdgeS000G017082F03U
  have hBridge8 : (q11EdgeS000G017082F03U ^ 2) = N3.frac (54519829945635112251366445256392620721790121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54519829945635112251366445256392620721790121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (54521306328856264994242070256392620721790121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082F03U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (54521306328856264994242070256392620721790121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082F03LogArgument = N3.frac (54521306328856264994242070256392620721790121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54521306328856264994242070256392620721790121 : Int) * 1563063115207179488583807040719528025000000 = (54521306328856264994242070256392620721790121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082F03U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082F03AtanArgument_exact : q11EdgeS000G017082F03U / q11EdgeS000G017082Y = q11EdgeS000G017082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G017082F03U = N3.frac (7383754461358741054989) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7383754461358741054989 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (7383754461358741054989 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082F03U / q11EdgeS000G017082Y) = N3.frac (7383754461358741054989) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082F03AtanArgument = N3.frac (7383754461358741054989) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7383754461358741054989 : Int) * 38423732525000000000 = (7383754461358741054989 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082F03U / q11EdgeS000G017082Y) = q11EdgeS000G017082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082F03LogK : Int := 5
def q11EdgeS000G017082F03LogDown : Rat := ((599252135987 : Rat) / 549755813888)
def q11EdgeS000G017082F03LogUp : Rat := ((1198504271975 : Rat) / 1099511627776)
def q11EdgeS000G017082F03LogY : Rat := ((49496322099 : Rat) / 1149007949875)
theorem q11EdgeS000G017082F03LogK_exact : logRed q11EdgeS000G017082F03LogArgument = q11EdgeS000G017082F03LogK := by
  have hBridge1 : q11EdgeS000G017082F03LogArgument = N3.frac (54521306328856264994242070256392620721790121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-272446787102639955450162007107239213743719 : Int) * 54521306328856264994242070256392620721790121 + (9503234126260374360512922577633587073674712 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082F03LogArgument.num = (54521306328856264994242070256392620721790121 : Int) ∧ q11EdgeS000G017082F03LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (-272446787102639955450162007107239213743719) (9503234126260374360512922577633587073674712) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54521306328856264994242070256392620721790121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54521306328856264994242070256392620721790121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54521306328856264994242070256392620721790121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50018019686629743634681825303024896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54521306328856264994242070256392620721790121 : Int) * 1 * (50018019686629743634681825303024896800000000 : Int) = (54521306328856264994242070256392620721790121 : Int) * 1563063115207179488583807040719528025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082F03LogArgument / pow2z (5 : Int)) = N3.frac (54521306328856264994242070256392620721790121) (50018019686629743634681825303024896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50018019686629743634681825303024896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50018019686629743634681825303024896799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54521306328856264994242070256392620721790121 : Int) * 3 ≤ (4 : Int) * 50018019686629743634681825303024896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36508159759950179556001090442921725034629637 rfl
  have hBridge42 : (q11EdgeS000G017082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50018019686629743634681825303024896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50018019686629743634681825303024896799999999 rfl
  have hInt45 : (2 : Int) * 50018019686629743634681825303024896800000000 ≤ (54521306328856264994242070256392620721790121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63527879613309307713362560163128068565370363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G017082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54521306328856264994242070256392620721790121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G017082F03LogDown_exact : rdn (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK) = q11EdgeS000G017082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogArgument = N3.frac (54521306328856264994242070256392620721790121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50018019686629743634681825303024896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54521306328856264994242070256392620721790121 : Int) * 1 * (50018019686629743634681825303024896800000000 : Int) = (54521306328856264994242070256392620721790121 : Int) * 1563063115207179488583807040719528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK) = N3.frac (54521306328856264994242070256392620721790121) (50018019686629743634681825303024896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50018019686629743634681825303024896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198504271974 : Int) * 50018019686629743634681825303024896800000000 ≤ (54521306328856264994242070256392620721790121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9302167576104283055098200289561690146000896 rfl
  have hInt18 : (54521306328856264994242070256392620721790121 : Int) * 1099511627776 < ((1198504271974 : Int)+1) * 50018019686629743634681825303024896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40715852110525460579583625013463206653999103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK)) = N3.frac (1198504271974) 1099511627776 := root129_rdn_cert (1198504271974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F03LogDown = N3.frac (599252135987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198504271974 : Int) * 549755813888 = (599252135987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK)) = q11EdgeS000G017082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F03LogUp_exact : rup (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK) = q11EdgeS000G017082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogArgument = N3.frac (54521306328856264994242070256392620721790121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50018019686629743634681825303024896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54521306328856264994242070256392620721790121 : Int) * 1 * (50018019686629743634681825303024896800000000 : Int) = (54521306328856264994242070256392620721790121 : Int) * 1563063115207179488583807040719528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK) = N3.frac (54521306328856264994242070256392620721790121) (50018019686629743634681825303024896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50018019686629743634681825303024896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198504271975 : Int)-1) * 50018019686629743634681825303024896800000000 < (54521306328856264994242070256392620721790121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9302167576104283055098200289561690146000895 rfl
  have hInt18 : (54521306328856264994242070256392620721790121 : Int) * 1099511627776 ≤ (1198504271975 : Int) * 50018019686629743634681825303024896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40715852110525460579583625013463206653999104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK)) = N3.frac (1198504271975) 1099511627776 := root129_rup_cert (1198504271975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082F03LogUp = N3.frac (1198504271975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198504271975 : Int) * 1099511627776 = (1198504271975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082F03LogArgument / pow2z q11EdgeS000G017082F03LogK)) = q11EdgeS000G017082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082F03LogY_exact : logCoordinate q11EdgeS000G017082F03LogDown = q11EdgeS000G017082F03LogY := by
  have hBridge1 : q11EdgeS000G017082F03LogDown = N3.frac (599252135987) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599252135987 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49496322099 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082F03LogDown - (1 : Rat)) = N3.frac (49496322099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599252135987 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149007949875 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082F03LogDown + (1 : Rat)) = N3.frac (1149007949875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49496322099 : Int) * 549755813888 * (1149007949875 : Int) = (49496322099 : Int) * 549755813888 * (1149007949875 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082F03LogDown - (1 : Rat)) / (q11EdgeS000G017082F03LogDown + (1 : Rat))) = N3.frac (49496322099) (1149007949875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082F03LogDown = ((q11EdgeS000G017082F03LogDown - (1 : Rat)) / (q11EdgeS000G017082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082F03LogDown = N3.frac (49496322099) (1149007949875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt23 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49496322099 : Int) * 1149007949875 = (49496322099 : Int) * 1149007949875 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082F03LogDown = q11EdgeS000G017082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082F03LogH0 : Rat := ((44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876 : Rat) / 44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875)
def q11EdgeS000G017082F03LogH1 : Rat := ((33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603 : Rat) / 100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625)
def q11EdgeS000G017082F03LogH2 : Rat := ((5069171431641861925755267399911628338206370909500128098388814144541951776 : Rat) / 25312257879382286518175516139790930811862250732973405541238445281982421875)
def q11EdgeS000G017082F03LogH3 : Rat := ((19200482084628906166898402776362234201028498951207 : Rat) / 134209376679173897150472180642606730451971923828125)
def q11EdgeS000G017082F03LogH4 : Rat := ((14544460930747407239564084 : Rat) / 130701707618719100739046875)
def q11EdgeS000G017082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F03LogP1 : Rat := ((2449885901327955765801 : Rat) / 1320219268875950512515625)
def q11EdgeS000G017082F03LogP2 : Rat := ((6001940929525490214682610727724120361171601 : Rat) / 1742978917911349313642495852501386109765869140625)
def q11EdgeS000G017082F03LogP3 : Rat := ((14704070463847704230899289126628839785830074926404630111528217401 : Rat) / 2301114352671116956197774194526448255623840975724855049203495025634765625)
def q11EdgeS000G017082F03LogP4 : Rat := ((36023294921513305495861256108330922343723033757426354982299276558191143877165368903201 : Rat) / 3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625)
def q11EdgeS000G017082F03LogP5 : Rat := ((88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001 : Rat) / 4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625)
def q11EdgeS000G017082F03LogP6 : Rat := ((216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801 : Rat) / 5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625)
theorem q11EdgeS000G017082F03LogH6_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 6 0 = q11EdgeS000G017082F03LogH6 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082F03LogH5_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 5 1 = q11EdgeS000G017082F03LogH5 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449885901327955765801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320219268875950512515625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH6)) = q11EdgeS000G017082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 5 0 q11EdgeS000G017082F03LogH6 q11EdgeS000G017082F03LogH5 q11EdgeS000G017082F03LogH6_exact hBridge32
theorem q11EdgeS000G017082F03LogH4_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 4 2 = q11EdgeS000G017082F03LogH4 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH4 = N3.frac (14544460930747407239564084) (130701707618719100739046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14522411957635455637671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449885901327955765801 : Int) * (1 : Int) * (14522411957635455637671875 : Int) = (2449885901327955765801 : Int) * 1320219268875950512515625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH5) = N3.frac (2449885901327955765801) (14522411957635455637671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14522411957635455637671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130701707618719100739046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14522411957635455637671875 + (2449885901327955765801 : Int) * 9) * (130701707618719100739046875 : Int) = (14544460930747407239564084 : Int) * 9 * 14522411957635455637671875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH5)) = N3.frac (14544460930747407239564084) (130701707618719100739046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130701707618719100739046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130701707618719100739046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14544460930747407239564084 : Int) * 130701707618719100739046875 = (14544460930747407239564084 : Int) * 130701707618719100739046875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH5)) = q11EdgeS000G017082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 4 1 q11EdgeS000G017082F03LogH5 q11EdgeS000G017082F03LogH4 q11EdgeS000G017082F03LogH5_exact hBridge32
theorem q11EdgeS000G017082F03LogH3_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 3 3 = q11EdgeS000G017082F03LogH3 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH3 = N3.frac (19200482084628906166898402776362234201028498951207) (134209376679173897150472180642606730451971923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F03LogH4 = N3.frac (14544460930747407239564084) (130701707618719100739046875) := rfl
  have hInt19 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130701707618719100739046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19172768097024842450067454377515247207424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449885901327955765801 : Int) * (14544460930747407239564084 : Int) * (19172768097024842450067454377515247207424560546875 : Int) = (3959141086294816690135485549569570514848343476 : Int) * 1320219268875950512515625 * 130701707618719100739046875 := rfl
  have hBridge23 : ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH4) = N3.frac (3959141086294816690135485549569570514848343476) (19172768097024842450067454377515247207424560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19172768097024842450067454377515247207424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134209376679173897150472180642606730451971923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19172768097024842450067454377515247207424560546875 + (3959141086294816690135485549569570514848343476 : Int) * 7) * (134209376679173897150472180642606730451971923828125 : Int) = (19200482084628906166898402776362234201028498951207 : Int) * 7 * 19172768097024842450067454377515247207424560546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH4)) = N3.frac (19200482084628906166898402776362234201028498951207) (134209376679173897150472180642606730451971923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134209376679173897150472180642606730451971923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134209376679173897150472180642606730451971923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19200482084628906166898402776362234201028498951207 : Int) * 134209376679173897150472180642606730451971923828125 = (19200482084628906166898402776362234201028498951207 : Int) * 134209376679173897150472180642606730451971923828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH4)) = q11EdgeS000G017082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 3 2 q11EdgeS000G017082F03LogH4 q11EdgeS000G017082F03LogH3 q11EdgeS000G017082F03LogH4_exact hBridge32
theorem q11EdgeS000G017082F03LogH2_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 2 4 = q11EdgeS000G017082F03LogH2 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH2 = N3.frac (5069171431641861925755267399911628338206370909500128098388814144541951776) (25312257879382286518175516139790930811862250732973405541238445281982421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F03LogH3 = N3.frac (19200482084628906166898402776362234201028498951207) (134209376679173897150472180642606730451971923828125) := rfl
  have hInt19 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134209376679173897150472180642606730451971923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449885901327955765801 : Int) * (19200482084628906166898402776362234201028498951207 : Int) * (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) = (6719855765404622120164171953442175833920762905446990141125088145467401 : Int) * 1320219268875950512515625 * 134209376679173897150472180642606730451971923828125 := rfl
  have hBridge23 : ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH3) = N3.frac (6719855765404622120164171953442175833920762905446990141125088145467401) (25312257879382286518175516139790930811862250732973405541238445281982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25312257879382286518175516139790930811862250732973405541238445281982421875 + (6719855765404622120164171953442175833920762905446990141125088145467401 : Int) * 5) * (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) = (5069171431641861925755267399911628338206370909500128098388814144541951776 : Int) * 5 * 25312257879382286518175516139790930811862250732973405541238445281982421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH3)) = N3.frac (5069171431641861925755267399911628338206370909500128098388814144541951776) (25312257879382286518175516139790930811862250732973405541238445281982421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5069171431641861925755267399911628338206370909500128098388814144541951776 : Int) * 25312257879382286518175516139790930811862250732973405541238445281982421875 = (5069171431641861925755267399911628338206370909500128098388814144541951776 : Int) * 25312257879382286518175516139790930811862250732973405541238445281982421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH3)) = q11EdgeS000G017082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 2 3 q11EdgeS000G017082F03LogH3 q11EdgeS000G017082F03LogH2 q11EdgeS000G017082F03LogH3_exact hBridge32
theorem q11EdgeS000G017082F03LogH1_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 1 5 = q11EdgeS000G017082F03LogH1 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH1 = N3.frac (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603) (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F03LogH2 = N3.frac (5069171431641861925755267399911628338206370909500128098388814144541951776) (25312257879382286518175516139790930811862250732973405541238445281982421875) := rfl
  have hInt19 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25312257879382286518175516139790930811862250732973405541238445281982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33417730591117599861564529701980000503923806306705625830007866944057752087717247664928436279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449885901327955765801 : Int) * (5069171431641861925755267399911628338206370909500128098388814144541951776 : Int) * (33417730591117599861564529701980000503923806306705625830007866944057752087717247664928436279296875 : Int) = (12418891621793846812137196730159000237171395910942274184338859965437405176069826675069292012576 : Int) * 1320219268875950512515625 * 25312257879382286518175516139790930811862250732973405541238445281982421875 := rfl
  have hBridge23 : ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH2) = N3.frac (12418891621793846812137196730159000237171395910942274184338859965437405176069826675069292012576) (33417730591117599861564529701980000503923806306705625830007866944057752087717247664928436279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33417730591117599861564529701980000503923806306705625830007866944057752087717247664928436279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33417730591117599861564529701980000503923806306705625830007866944057752087717247664928436279296875 + (12418891621793846812137196730159000237171395910942274184338859965437405176069826675069292012576 : Int) * 3) * (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 : Int) = (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603 : Int) * 3 * 33417730591117599861564529701980000503923806306705625830007866944057752087717247664928436279296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH2)) = N3.frac (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603) (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603 : Int) * 100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 = (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603 : Int) * 100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH2)) = q11EdgeS000G017082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 1 4 q11EdgeS000G017082F03LogH2 q11EdgeS000G017082F03LogH1 q11EdgeS000G017082F03LogH2_exact hBridge32
theorem q11EdgeS000G017082F03LogH0_exact : hsum (q11EdgeS000G017082F03LogY ^ 2) 0 6 = q11EdgeS000G017082F03LogH0 := by
  have hBridge1 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt2 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge6 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge8 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082F03LogH0 = N3.frac (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876) (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082F03LogH1 = N3.frac (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603) (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625) := rfl
  have hInt19 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2449885901327955765801 : Int) * (33454987265982981402000941292170477504635320494438452652560883523954064303245457144953644155334603 : Int) * (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) = (27320300544012666337128490401047844620746781753805878041917197596856780749347984229279635834124299086246903508753104001 : Int) * 1320219268875950512515625 * 100253191773352799584693589105940001511771418920116877490023600832173256263151742994785308837890625 := rfl
  have hBridge23 : ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH1) = N3.frac (27320300544012666337128490401047844620746781753805878041917197596856780749347984229279635834124299086246903508753104001) (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 + (27320300544012666337128490401047844620746781753805878041917197596856780749347984229279635834124299086246903508753104001 : Int) * 1) * (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) = (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876 : Int) * 1 * 44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH1)) = N3.frac (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876) (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876 : Int) * 44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 = (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876 : Int) * 44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082F03LogY ^ 2) * q11EdgeS000G017082F03LogH1)) = q11EdgeS000G017082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 0 5 q11EdgeS000G017082F03LogH1 q11EdgeS000G017082F03LogH0 q11EdgeS000G017082F03LogH1_exact hBridge32
theorem q11EdgeS000G017082F03LogP0_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F03LogP0 := by
  have hBridge1 : q11EdgeS000G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082F03LogP1_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F03LogP1 := by
  have hBridge1 : q11EdgeS000G017082F03LogP1 = N3.frac (2449885901327955765801) (1320219268875950512515625) := rfl
  have hBridge2 : q11EdgeS000G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt4 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge8 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge10 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2449885901327955765801 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1 * 1320219268875950512515625 := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogP0 * (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2449885901327955765801 : Int) * 1320219268875950512515625 = (2449885901327955765801 : Int) * 1320219268875950512515625 := rfl
  have hBridge19 : (q11EdgeS000G017082F03LogP0 * (q11EdgeS000G017082F03LogY ^ 2)) = q11EdgeS000G017082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 0 q11EdgeS000G017082F03LogP0 q11EdgeS000G017082F03LogP1 q11EdgeS000G017082F03LogP0_exact hBridge19
theorem q11EdgeS000G017082F03LogP2_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F03LogP2 := by
  have hBridge1 : q11EdgeS000G017082F03LogP2 = N3.frac (6001940929525490214682610727724120361171601) (1742978917911349313642495852501386109765869140625) := rfl
  have hBridge2 : q11EdgeS000G017082F03LogP1 = N3.frac (2449885901327955765801) (1320219268875950512515625) := rfl
  have hBridge3 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt4 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge8 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge10 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge9.trans hBridge8
  have hInt11 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742978917911349313642495852501386109765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2449885901327955765801 : Int) * (2449885901327955765801 : Int) * (1742978917911349313642495852501386109765869140625 : Int) = (6001940929525490214682610727724120361171601 : Int) * 1320219268875950512515625 * 1320219268875950512515625 := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogP1 * (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (6001940929525490214682610727724120361171601) (1742978917911349313642495852501386109765869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742978917911349313642495852501386109765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742978917911349313642495852501386109765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6001940929525490214682610727724120361171601 : Int) * 1742978917911349313642495852501386109765869140625 = (6001940929525490214682610727724120361171601 : Int) * 1742978917911349313642495852501386109765869140625 := rfl
  have hBridge19 : (q11EdgeS000G017082F03LogP1 * (q11EdgeS000G017082F03LogY ^ 2)) = q11EdgeS000G017082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 1 q11EdgeS000G017082F03LogP1 q11EdgeS000G017082F03LogP2 q11EdgeS000G017082F03LogP1_exact hBridge19
theorem q11EdgeS000G017082F03LogP3_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F03LogP3 := by
  have hBridge1 : q11EdgeS000G017082F03LogP3 = N3.frac (14704070463847704230899289126628839785830074926404630111528217401) (2301114352671116956197774194526448255623840975724855049203495025634765625) := rfl
  have hBridge2 : q11EdgeS000G017082F03LogP2 = N3.frac (6001940929525490214682610727724120361171601) (1742978917911349313642495852501386109765869140625) := rfl
  have hBridge3 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt4 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge8 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge10 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge9.trans hBridge8
  have hInt11 : (1742978917911349313642495852501386109765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2301114352671116956197774194526448255623840975724855049203495025634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6001940929525490214682610727724120361171601 : Int) * (2449885901327955765801 : Int) * (2301114352671116956197774194526448255623840975724855049203495025634765625 : Int) = (14704070463847704230899289126628839785830074926404630111528217401 : Int) * 1742978917911349313642495852501386109765869140625 * 1320219268875950512515625 := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogP2 * (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (14704070463847704230899289126628839785830074926404630111528217401) (2301114352671116956197774194526448255623840975724855049203495025634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301114352671116956197774194526448255623840975724855049203495025634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2301114352671116956197774194526448255623840975724855049203495025634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14704070463847704230899289126628839785830074926404630111528217401 : Int) * 2301114352671116956197774194526448255623840975724855049203495025634765625 = (14704070463847704230899289126628839785830074926404630111528217401 : Int) * 2301114352671116956197774194526448255623840975724855049203495025634765625 := rfl
  have hBridge19 : (q11EdgeS000G017082F03LogP2 * (q11EdgeS000G017082F03LogY ^ 2)) = q11EdgeS000G017082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 2 q11EdgeS000G017082F03LogP2 q11EdgeS000G017082F03LogP3 q11EdgeS000G017082F03LogP2_exact hBridge19
theorem q11EdgeS000G017082F03LogP4_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F03LogP4 := by
  have hBridge1 : q11EdgeS000G017082F03LogP4 = N3.frac (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201) (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625) := rfl
  have hBridge2 : q11EdgeS000G017082F03LogP3 = N3.frac (14704070463847704230899289126628839785830074926404630111528217401) (2301114352671116956197774194526448255623840975724855049203495025634765625) := rfl
  have hBridge3 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt4 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge8 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge10 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge9.trans hBridge8
  have hInt11 : (2301114352671116956197774194526448255623840975724855049203495025634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14704070463847704230899289126628839785830074926404630111528217401 : Int) * (2449885901327955765801 : Int) * (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 : Int) = (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201 : Int) * 2301114352671116956197774194526448255623840975724855049203495025634765625 * 1320219268875950512515625 := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogP3 * (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201) (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201 : Int) * 3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 = (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201 : Int) * 3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 := rfl
  have hBridge19 : (q11EdgeS000G017082F03LogP3 * (q11EdgeS000G017082F03LogY ^ 2)) = q11EdgeS000G017082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 3 q11EdgeS000G017082F03LogP3 q11EdgeS000G017082F03LogP4 q11EdgeS000G017082F03LogP3_exact hBridge19
theorem q11EdgeS000G017082F03LogP5_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F03LogP5 := by
  have hBridge1 : q11EdgeS000G017082F03LogP5 = N3.frac (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001) (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625) := rfl
  have hBridge2 : q11EdgeS000G017082F03LogP4 = N3.frac (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201) (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625) := rfl
  have hBridge3 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt4 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge8 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge10 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge9.trans hBridge8
  have hInt11 : (3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36023294921513305495861256108330922343723033757426354982299276558191143877165368903201 : Int) * (2449885901327955765801 : Int) * (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 : Int) = (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001 : Int) * 3037975508283418169233139063816363682174891482427784166364351540368886553428840696811676025390625 * 1320219268875950512515625 := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogP4 * (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001) (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001 : Int) * 4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 = (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001 : Int) * 4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 := rfl
  have hBridge19 : (q11EdgeS000G017082F03LogP4 * (q11EdgeS000G017082F03LogY ^ 2)) = q11EdgeS000G017082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 4 q11EdgeS000G017082F03LogP4 q11EdgeS000G017082F03LogP5 q11EdgeS000G017082F03LogP4_exact hBridge19
theorem q11EdgeS000G017082F03LogP6_exact : (q11EdgeS000G017082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F03LogP6 := by
  have hBridge1 : q11EdgeS000G017082F03LogP6 = N3.frac (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801) (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625) := rfl
  have hBridge2 : q11EdgeS000G017082F03LogP5 = N3.frac (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001) (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625) := rfl
  have hBridge3 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hInt4 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge8 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge10 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge9.trans hBridge8
  have hInt11 : (4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88252962347594395990876475485656095575266392904430230398315836921492320491139777250987904504866955395229001 : Int) * (2449885901327955765801 : Int) * (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 : Int) = (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801 : Int) * 4010793804408978475413651484082353250730701652069858066178019376099656976658600563181936349144730717875063419342041015625 * 1320219268875950512515625 := rfl
  have hBridge15 : (q11EdgeS000G017082F03LogP5 * (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801) (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801 : Int) * 5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 = (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801 : Int) * 5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 := rfl
  have hBridge19 : (q11EdgeS000G017082F03LogP5 * (q11EdgeS000G017082F03LogY ^ 2)) = q11EdgeS000G017082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03LogY ^ 2) 5 q11EdgeS000G017082F03LogP5 q11EdgeS000G017082F03LogP6 q11EdgeS000G017082F03LogP5_exact hBridge19
def q11EdgeS000G017082F03LogPositive : QI := ⟨((1952701939179 : Rat) / 549755813888), ((488175484795 : Rat) / 137438953472)⟩
theorem q11EdgeS000G017082F03LogPositive_exact : logPos q11EdgeS000G017082F03LogArgument q11EdgeS000G017082F03LogK = q11EdgeS000G017082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082F03LogArgument q11EdgeS000G017082F03LogK q11EdgeS000G017082F03LogDown q11EdgeS000G017082F03LogUp q11EdgeS000G017082F03LogY q11EdgeS000G017082F03LogH0 q11EdgeS000G017082F03LogP6 q11EdgeS000G017082F03LogPositive
    q11EdgeS000G017082F03LogDown_exact q11EdgeS000G017082F03LogUp_exact q11EdgeS000G017082F03LogY_exact q11EdgeS000G017082F03LogH0_exact q11EdgeS000G017082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03LogDown = N3.frac (599252135987) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082F03LogUp = N3.frac (1198504271975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082F03LogY = N3.frac (49496322099) (1149007949875) := rfl
  have hBridge7 : q11EdgeS000G017082F03LogH0 = N3.frac (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876) (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875) := rfl
  have hBridge8 : q11EdgeS000G017082F03LogP6 = N3.frac (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801) (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599252135987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599252135986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149007949875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149007949874 rfl
  have hInt15 : (0 : Int) * 1149007949875 ≤ (49496322099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49496322099 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G017082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49496322099 : Int) * (44146052149042775895887294815306933602658464954522244606000130334693083523993954179230579476426162195711944516271204275876 : Int) * (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) = (2185067216568272390271910833580204701145189864077936405679047799081949536411114750983843937755608101429375482398976273277384551383724 : Int) * 1149007949875 * 44118731848498763229550166324905885758037718172768438727958213137096226743244606195001299840592037896625697612762451171875 := rfl
  have hBridge21 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0) = N3.frac (2185067216568272390271910833580204701145189864077936405679047799081949536411114750983843937755608101429375482398976273277384551383724) (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2185067216568272390271910833580204701145189864077936405679047799081949536411114750983843937755608101429375482398976273277384551383724 : Int) * (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) = (4370134433136544780543821667160409402290379728155872811358095598163899072822229501967687875511216202858750964797952546554769102767448 : Int) * 1 * 50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) = N3.frac (4370134433136544780543821667160409402290379728155872811358095598163899072822229501967687875511216202858750964797952546554769102767448) (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6084143322015155094631320058961524827270624652698129159870712059843526742892900121972572772785226919333589431349507289627956100592200527898967266082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49496322099 : Int) * (216209688205798439855571340812204935011647768511000199410566951834833819409270979989888075651688236709249312304476536644719194801 : Int) * (6084143322015155094631320058961524827270624652698129159870712059843526742892900121972572772785226919333589431349507289627956100592200527898967266082763671875 : Int) = (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * 1149007949875 * 5295127264069013624004905067856265016053768626844444582151296370588592349788767053958302598802745223985554307389867561883875168859958648681640625 := rfl
  have hBridge31 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) = N3.frac (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299) (6084143322015155094631320058961524827270624652698129159870712059843526742892900121972572772785226919333589431349507289627956100592200527898967266082763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149007949875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49496322099 : Int) * (49496322099 : Int) * (1320219268875950512515625 : Int) = (2449885901327955765801 : Int) * 1149007949875 * 1149007949875 := rfl
  have hBridge36 : (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) = N3.frac (2449885901327955765801) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G017082F03LogY ^ 2) = (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogY) := pow_two q11EdgeS000G017082F03LogY
  have hBridge38 : (q11EdgeS000G017082F03LogY ^ 2) = N3.frac (2449885901327955765801) (1320219268875950512515625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320219268875950512515625 - (2449885901327955765801 : Int) * 1) * (1320219268875950512515625 : Int) = (1317769382974622556749824 : Int) * 1 * 1320219268875950512515625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2)) = N3.frac (1317769382974622556749824) (1320219268875950512515625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6084143322015155094631320058961524827270624652698129159870712059843526742892900121972572772785226919333589431349507289627956100592200527898967266082763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320219268875950512515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6072853184613241369786711929835407154180352750910293973983202288051122592164007625387177607319538544849617596244698820918528000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317769382974622556749824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * 1320219268875950512515625 * (6072853184613241369786711929835407154180352750910293973983202288051122592164007625387177607319538544849617596244698820918528000000000000000000000000000000000 : Int) = (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * 6084143322015155094631320058961524827270624652698129159870712059843526742892900121972572772785226919333589431349507289627956100592200527898967266082763671875 * (1317769382974622556749824 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))) = N3.frac (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299) (6072853184613241369786711929835407154180352750910293973983202288051122592164007625387177607319538544849617596244698820918528000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6072853184613241369786711929835407154180352750910293973983202288051122592164007625387177607319538544849617596244698820918528000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * (3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 : Int) = (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * 1 * 6072853184613241369786711929835407154180352750910293973983202288051122592164007625387177607319538544849617596244698820918528000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2)))) = N3.frac (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299) (3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G017082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G017082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G017082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G017082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198504271975 : Int) * 549755813888 - (599252135987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G017082F03LogUp - q11EdgeS000G017082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198504271974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599252135987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198504271974 : Int) = (1 : Int) * 1099511627776 * (599252135987 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G017082F03LogUp - q11EdgeS000G017082F03LogDown) / q11EdgeS000G017082F03LogDown) = N3.frac (1) (1198504271974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4370134433136544780543821667160409402290379728155872811358095598163899072822229501967687875511216202858750964797952546554769102767448 : Int) * 3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 - (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * 50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625) * (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 : Int) = (2879414677735248148100841725289047980659447175514233668338718979589811435525801916436811862627341699335243404452273846061047946329805443032050089474849184287 : Int) * 50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 * 3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) = N3.frac (2879414677735248148100841725289047980659447175514233668338718979589811435525801916436811862627341699335243404452273846061047946329805443032050089474849184287) (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G017082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2879414677735248148100841725289047980659447175514233668338718979589811435525801916436811862627341699335243404452273846061047946329805443032050089474849184287 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000) * (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 : Int) = (118637393906636963942905817268042178628422843947545391715462066307217358463267456998961867054850884202349182527976161290201177611926411853506949929474849184287 : Int) * 33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogK : Rat) * L2.lo)) = N3.frac (118637393906636963942905817268042178628422843947545391715462066307217358463267456998961867054850884202349182527976161290201177611926411853506949929474849184287) (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4370134433136544780543821667160409402290379728155872811358095598163899072822229501967687875511216202858750964797952546554769102767448 : Int) * 3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 + (10701584368358560978563038124514199733733880266955055494678651792221553773619674332352883955415240297290359774316614617354997993278222207299 : Int) * 50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625) * (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) = (575882935547049676707139565835477901809257182965325562096816970520206463691228269062198976452035402219738084717512077289792596259065404968401188319147548973 : Int) * 50692773632328433034858470627445374947163878860615694835915819321323227800853632969770168002798821769850199994281865656375885009765625 * 3036426592306620684893355964917703577090176375455146986991601144025561296082003812693588803659769272424808798122349410459264000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) = N3.frac (575882935547049676707139565835477901809257182965325562096816970520206463691228269062198976452035402219738084717512077289792596259065404968401188319147548973) (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198504271974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((575882935547049676707139565835477901809257182965325562096816970520206463691228269062198976452035402219738084717512077289792596259065404968401188319147548973 : Int) * 1198504271974 + (1 : Int) * 6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000) * (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) = (575882935552623406112435738589798366688193617792193442740883534404867571664197950440754479926926928061874317062314367153331796259065404968401188319147548973 : Int) * 6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 * 1198504271974 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogUp - q11EdgeS000G017082F03LogDown) / q11EdgeS000G017082F03LogDown)) = N3.frac (575882935552623406112435738589798366688193617792193442740883534404867571664197950440754479926926928061874317062314367153331796259065404968401188319147548973) (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G017082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((575882935552623406112435738589798366688193617792193442740883534404867571664197950440754479926926928061874317062314367153331796259065404968401188319147548973 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000) * (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Int) = (23727478781332966565106831539655797323774699887812519791513544940060383594069436579530046692628537470604291618607349317978030626157732530578433060319147548973 : Int) * 6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogUp - q11EdgeS000G017082F03LogDown) / q11EdgeS000G017082F03LogDown)) + ((q11EdgeS000G017082F03LogK : Rat) * L2.hi)) = N3.frac (23727478781332966565106831539655797323774699887812519791513544940060383594069436579530046692628537470604291618607349317978030626157732530578433060319147548973) (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905403878358 : Int) * 33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 ≤ (118637393906636963942905817268042178628422843947545391715462066307217358463267456998961867054850884202349182527976161290201177611926411853506949929474849184287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8848807818709594670282829469729025336082999545711444282778010518428307458114638191171457221707470118143145242347883329003896176407771085819827467505171955712 rfl
  have hInt114 : (118637393906636963942905817268042178628422843947545391715462066307217358463267456998961867054850884202349182527976161290201177611926411853506949929474849184287 : Int) * 1099511627776 < ((3905403878358 : Int)+1) * 33400692515372827533826915614094739347991940130006616856907612584281174256902041939629476840257461996672896779345843515051904000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24551884696663232863544086144365714011908940584295172574129602065852866798787403748458019618549991878529751536997960186048007823592228914180172532494828044287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogK : Rat) * L2.lo))) = N3.frac (3905403878358) 1099511627776 := root129_rdn_cert (3905403878358 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905403878360 : Int)-1) * 6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 < (23727478781332966565106831539655797323774699887812519791513544940060383594069436579530046692628537470604291618607349317978030626157732530578433060319147548973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218055161264328563120167317279593854473790819366602597294176635062550455192561837356217235057820675052916676664859815999912025520628990959115632023907074047 rfl
  have hInt118 : (23727478781332966565106831539655797323774699887812519791513544940060383594069436579530046692628537470604291618607349317978030626157732530578433060319147548973 : Int) * 1099511627776 ≤ (3905403878360 : Int) * 6680138503074565506765383122818947869598388026001323371381522516856234851380408387925895368051492399334579355869168703010380800000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5462083341810236943645215805539354015124597206634720774087345881793684396187846550569678132993671724281662679204308887010468774479371009040884367976092925952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogUp - q11EdgeS000G017082F03LogDown) / q11EdgeS000G017082F03LogDown)) + ((q11EdgeS000G017082F03LogK : Rat) * L2.hi))) = N3.frac (3905403878360) 1099511627776 := root129_rup_cert (3905403878360 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G017082F03LogPositive.lo = N3.frac (1952701939179) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G017082F03LogPositive.hi = N3.frac (488175484795) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905403878358 : Int) * 549755813888 = (1952701939179 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogK : Rat) * L2.lo))) = q11EdgeS000G017082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905403878360 : Int) * 137438953472 = (488175484795 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082F03LogY * q11EdgeS000G017082F03LogP6) / ((1 : Rat) - (q11EdgeS000G017082F03LogY ^ 2))))) + ((q11EdgeS000G017082F03LogUp - q11EdgeS000G017082F03LogDown) / q11EdgeS000G017082F03LogDown)) + ((q11EdgeS000G017082F03LogK : Rat) * L2.hi))) = q11EdgeS000G017082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G017082F03LogValue : QI := ⟨((1952701939179 : Rat) / 549755813888), ((488175484795 : Rat) / 137438953472)⟩
theorem q11EdgeS000G017082F03LogValue_exact : logI q11EdgeS000G017082F03LogArgument = q11EdgeS000G017082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082F03LogArgument q11EdgeS000G017082F03LogK q11EdgeS000G017082F03LogPositive q11EdgeS000G017082F03LogValue q11EdgeS000G017082F03LogK_exact q11EdgeS000G017082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03LogArgument = N3.frac (54521306328856264994242070256392620721790121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (54521306328856264994242070256392620721790121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54521306328856264994242070256392620721790120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F03LogPositive.lo = N3.frac (1952701939179) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G017082F03LogPositive.hi = N3.frac (488175484795) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G017082F03LogValue.lo = N3.frac (1952701939179) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G017082F03LogValue.hi = N3.frac (488175484795) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952701939179 : Int) * 549755813888 = (1952701939179 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G017082F03LogPositive.lo = q11EdgeS000G017082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (488175484795 : Int) * 137438953472 = (488175484795 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G017082F03LogPositive.hi = q11EdgeS000G017082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082F03AtanMagnitude : Rat := ((7383754461358741054989 : Rat) / 38423732525000000000)
def q11EdgeS000G017082F03AtanReduced : Rat := ((38423732525000000000 : Rat) / 7383754461358741054989)
def q11EdgeS000G017082F03AtanRatio : Rat := ((38423732525000000000 : Rat) / 7383754461358741054989)
def q11EdgeS000G017082F03AtanDown : Rat := ((2860830551 : Rat) / 549755813888)
def q11EdgeS000G017082F03AtanUp : Rat := ((5721661103 : Rat) / 1099511627776)
def q11EdgeS000G017082F03AtanIndex : Nat := 0
theorem q11EdgeS000G017082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082F03AtanArgument = q11EdgeS000G017082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082F03AtanArgument = N3.frac (7383754461358741054989) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (7383754461358741054989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383754461358741054989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082F03AtanMagnitude = N3.frac (7383754461358741054989) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383754461358741054989 : Int) * 38423732525000000000 = (7383754461358741054989 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082F03AtanArgument = q11EdgeS000G017082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082F03AtanMagnitude = q11EdgeS000G017082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G017082F03AtanMagnitude = N3.frac (7383754461358741054989) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (7383754461358741054989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345330728833741054988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (7383754461358741054989 : Int) = (38423732525000000000 : Int) * 1 * (7383754461358741054989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082F03AtanMagnitude) = N3.frac (38423732525000000000) (7383754461358741054989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082F03AtanReduced = N3.frac (38423732525000000000) (7383754461358741054989) := rfl
  have hInt14 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 7383754461358741054989 = (38423732525000000000 : Int) * 7383754461358741054989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082F03AtanMagnitude) = q11EdgeS000G017082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082F03AtanIndex_exact : atIdx q11EdgeS000G017082F03AtanReduced = q11EdgeS000G017082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G017082F03AtanReduced = N3.frac (38423732525000000000) (7383754461358741054989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7383754461358741054989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7383754461358741054988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 7383754461358741054989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7076364601158741054988 rfl
  have hBridge13 : q11EdgeS000G017082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082F03AtanIndex]
theorem q11EdgeS000G017082F03AtanRatio_exact : (q11EdgeS000G017082F03AtanReduced - (q11EdgeS000G017082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082F03AtanReduced * ((q11EdgeS000G017082F03AtanIndex : Rat) / 4)) = q11EdgeS000G017082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G017082F03AtanReduced = N3.frac (38423732525000000000) (7383754461358741054989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 7383754461358741054989) * (7383754461358741054989 : Int) = (38423732525000000000 : Int) * 7383754461358741054989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082F03AtanReduced - ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (7383754461358741054989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7383754461358741054989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082F03AtanReduced * ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082F03AtanReduced * ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (7383754461358741054989 : Int) = (38423732525000000000 : Int) * 7383754461358741054989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F03AtanReduced - ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F03AtanReduced * ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (7383754461358741054989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082F03AtanRatio = N3.frac (38423732525000000000) (7383754461358741054989) := rfl
  have hInt35 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7383754461358741054989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 7383754461358741054989 = (38423732525000000000 : Int) * 7383754461358741054989 := rfl
  have hBridge38 : ((q11EdgeS000G017082F03AtanReduced - ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082F03AtanReduced * ((q11EdgeS000G017082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082F03AtanDown_exact : rdn q11EdgeS000G017082F03AtanRatio = q11EdgeS000G017082F03AtanDown := by
  have hBridge1 : q11EdgeS000G017082F03AtanRatio = N3.frac (38423732525000000000) (7383754461358741054989) := rfl
  have hInt2 : 0 < (7383754461358741054989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5721661102 : Int) * 7383754461358741054989 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5517113852378995662122 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((5721661102 : Int)+1) * 7383754461358741054989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1866640608979745392866 rfl
  have hBridge5 : (rdn q11EdgeS000G017082F03AtanRatio) = N3.frac (5721661102) 1099511627776 := root129_rdn_cert (5721661102 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5721661102 : Int) * 549755813888 = (2860830551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082F03AtanRatio) = q11EdgeS000G017082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082F03AtanUp_exact : rup q11EdgeS000G017082F03AtanRatio = q11EdgeS000G017082F03AtanUp := by
  have hBridge1 : q11EdgeS000G017082F03AtanRatio = N3.frac (38423732525000000000) (7383754461358741054989) := rfl
  have hInt2 : 0 < (7383754461358741054989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5721661103 : Int)-1) * 7383754461358741054989 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5517113852378995662121 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (5721661103 : Int) * 7383754461358741054989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1866640608979745392867 rfl
  have hBridge5 : (rup q11EdgeS000G017082F03AtanRatio) = N3.frac (5721661103) 1099511627776 := root129_rup_cert (5721661103 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082F03AtanUp = N3.frac (5721661103) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5721661103 : Int) * 1099511627776 = (5721661103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082F03AtanRatio) = q11EdgeS000G017082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082F03AtanH0 : Rat := ((8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G017082F03AtanH1 : Rat := ((9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G017082F03AtanH2 : Rat := ((19131270823953611588334773322745980556219579894241966016532089497362283317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G017082F03AtanH3 : Rat := ((9042850920434770560371827982235629167980884932639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G017082F03AtanH4 : Rat := ((3324472344777256415769575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G017082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082F03AtanP1 : Rat := ((8184351441534963601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G017082F03AtanP2 : Rat := ((66983608518555436718739984136394887201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G017082F03AtanP3 : Rat := ((548217392938052856168464592616205401704825490656035770801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G017082F03AtanP4 : Rat := ((4486803810167092467773511653200135520501835613755923379660654822573513614401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G017082F03AtanP5 : Rat := ((36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G017082F03AtanP6 : Rat := ((300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G017082F03AtanH6_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 6 0 = q11EdgeS000G017082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082F03AtanH5_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 5 1 = q11EdgeS000G017082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8184351441534963601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH6)) = q11EdgeS000G017082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F03AtanDown ^ 2) 5 0 q11EdgeS000G017082F03AtanH6 q11EdgeS000G017082F03AtanH5 q11EdgeS000G017082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63b7afe214f22f6f : q11EdgeS000G017082F03AtanH4 = N3.frac (3324472344777256415769575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanH4_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 4 2 = q11EdgeS000G017082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH4 = N3.frac (3324472344777256415769575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63b7afe214f22f6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8184351441534963601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-8184351441534963601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH5) = N3.frac (-8184351441534963601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-8184351441534963601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324472344777256415769575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH5)) = N3.frac (3324472344777256415769575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324472344777256415769575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324472344777256415769575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH5)) = q11EdgeS000G017082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F03AtanDown ^ 2) 4 1 q11EdgeS000G017082F03AtanH5 q11EdgeS000G017082F03AtanH4 q11EdgeS000G017082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_429ba01ea445e441 : q11EdgeS000G017082F03AtanH3 = N3.frac (9042850920434770560371827982235629167980884932639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanH3_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 3 3 = q11EdgeS000G017082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH3 = N3.frac (9042850920434770560371827982235629167980884932639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_429ba01ea445e441
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F03AtanH4 = N3.frac (3324472344777256415769575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63b7afe214f22f6f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8184351441534963601 : Int) * (3324472344777256415769575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-27208650027320859067417170910288020028239575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH4) = N3.frac (-27208650027320859067417170910288020028239575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-27208650027320859067417170910288020028239575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042850920434770560371827982235629167980884932639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH4)) = N3.frac (9042850920434770560371827982235629167980884932639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042850920434770560371827982235629167980884932639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042850920434770560371827982235629167980884932639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH4)) = q11EdgeS000G017082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F03AtanDown ^ 2) 3 2 q11EdgeS000G017082F03AtanH4 q11EdgeS000G017082F03AtanH3 q11EdgeS000G017082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_463d6c4e64e9b289 : q11EdgeS000G017082F03AtanH2 = N3.frac (19131270823953611588334773322745980556219579894241966016532089497362283317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanH2_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 2 4 = q11EdgeS000G017082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH2 = N3.frac (19131270823953611588334773322745980556219579894241966016532089497362283317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_463d6c4e64e9b289
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F03AtanH3 = N3.frac (9042850920434770560371827982235629167980884932639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_429ba01ea445e441
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8184351441534963601 : Int) * (9042850920434770560371827982235629167980884932639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-74009869966246086873985497186799594978835322869102875685530201873039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH3) = N3.frac (-74009869966246086873985497186799594978835322869102875685530201873039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-74009869966246086873985497186799594978835322869102875685530201873039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131270823953611588334773322745980556219579894241966016532089497362283317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH3)) = N3.frac (19131270823953611588334773322745980556219579894241966016532089497362283317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131270823953611588334773322745980556219579894241966016532089497362283317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131270823953611588334773322745980556219579894241966016532089497362283317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH3)) = q11EdgeS000G017082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F03AtanDown ^ 2) 2 3 q11EdgeS000G017082F03AtanH3 q11EdgeS000G017082F03AtanH2 q11EdgeS000G017082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c8954f524a073641 : q11EdgeS000G017082F03AtanH1 = N3.frac (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanH1_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 1 5 = q11EdgeS000G017082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH1 = N3.frac (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8954f524a073641
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F03AtanH2 = N3.frac (19131270823953611588334773322745980556219579894241966016532089497362283317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_463d6c4e64e9b289
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8184351441534963601 : Int) * (19131270823953611588334773322745980556219579894241966016532089497362283317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-156577043946420531851830461946675323972508625186485071577008317806001601294102416881844544517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH2) = N3.frac (-156577043946420531851830461946675323972508625186485071577008317806001601294102416881844544517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-156577043946420531851830461946675323972508625186485071577008317806001601294102416881844544517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH2)) = N3.frac (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH2)) = q11EdgeS000G017082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F03AtanDown ^ 2) 1 4 q11EdgeS000G017082F03AtanH2 q11EdgeS000G017082F03AtanH1 q11EdgeS000G017082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f3520f8782fde3c : q11EdgeS000G017082F03AtanH0 = N3.frac (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanH0_exact : hsum (-q11EdgeS000G017082F03AtanDown ^ 2) 0 6 = q11EdgeS000G017082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge8 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (-8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082F03AtanH0 = N3.frac (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f3520f8782fde3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082F03AtanH1 = N3.frac (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8954f524a073641
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8184351441534963601 : Int) * (9636816182677347115273812507920212279231198285601118004337927120723849401823080254132029133626363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-78871090416502810988208567942674454120787589842498179036424358618675768928255707107545089821711371009400752339013163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH1) = N3.frac (-78871090416502810988208567942674454120787589842498179036424358618675768928255707107545089821711371009400752339013163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-78871090416502810988208567942674454120787589842498179036424358618675768928255707107545089821711371009400752339013163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH1)) = N3.frac (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082F03AtanDown ^ 2)) * q11EdgeS000G017082F03AtanH1)) = q11EdgeS000G017082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082F03AtanDown ^ 2) 0 5 q11EdgeS000G017082F03AtanH1 q11EdgeS000G017082F03AtanH0 q11EdgeS000G017082F03AtanH1_exact hBridge33
theorem q11EdgeS000G017082F03AtanP0_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1b8b3556d64dd17 : q11EdgeS000G017082F03AtanP1 = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanP1_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP1 = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1b8b3556d64dd17
  have hBridge2 : q11EdgeS000G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge10 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8184351441534963601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03AtanP0 * (q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8184351441534963601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (8184351441534963601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F03AtanP0 * (q11EdgeS000G017082F03AtanDown ^ 2)) = q11EdgeS000G017082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03AtanDown ^ 2) 0 q11EdgeS000G017082F03AtanP0 q11EdgeS000G017082F03AtanP1 q11EdgeS000G017082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec63e2e880e564b8 : q11EdgeS000G017082F03AtanP2 = N3.frac (66983608518555436718739984136394887201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanP2_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP2 = N3.frac (66983608518555436718739984136394887201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec63e2e880e564b8
  have hBridge2 : q11EdgeS000G017082F03AtanP1 = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f1b8b3556d64dd17
  have hBridge3 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge10 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8184351441534963601 : Int) * (8184351441534963601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (66983608518555436718739984136394887201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03AtanP1 * (q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (66983608518555436718739984136394887201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66983608518555436718739984136394887201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (66983608518555436718739984136394887201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F03AtanP1 * (q11EdgeS000G017082F03AtanDown ^ 2)) = q11EdgeS000G017082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03AtanDown ^ 2) 1 q11EdgeS000G017082F03AtanP1 q11EdgeS000G017082F03AtanP2 q11EdgeS000G017082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2d9626272c3a21b1 : q11EdgeS000G017082F03AtanP3 = N3.frac (548217392938052856168464592616205401704825490656035770801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanP3_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP3 = N3.frac (548217392938052856168464592616205401704825490656035770801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d9626272c3a21b1
  have hBridge2 : q11EdgeS000G017082F03AtanP2 = N3.frac (66983608518555436718739984136394887201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec63e2e880e564b8
  have hBridge3 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge10 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66983608518555436718739984136394887201 : Int) * (8184351441534963601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (548217392938052856168464592616205401704825490656035770801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03AtanP2 * (q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (548217392938052856168464592616205401704825490656035770801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (548217392938052856168464592616205401704825490656035770801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (548217392938052856168464592616205401704825490656035770801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F03AtanP2 * (q11EdgeS000G017082F03AtanDown ^ 2)) = q11EdgeS000G017082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03AtanDown ^ 2) 2 q11EdgeS000G017082F03AtanP2 q11EdgeS000G017082F03AtanP3 q11EdgeS000G017082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8c8835cb68f8ca7c : q11EdgeS000G017082F03AtanP4 = N3.frac (4486803810167092467773511653200135520501835613755923379660654822573513614401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanP4_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP4 = N3.frac (4486803810167092467773511653200135520501835613755923379660654822573513614401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c8835cb68f8ca7c
  have hBridge2 : q11EdgeS000G017082F03AtanP3 = N3.frac (548217392938052856168464592616205401704825490656035770801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d9626272c3a21b1
  have hBridge3 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge10 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (548217392938052856168464592616205401704825490656035770801 : Int) * (8184351441534963601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4486803810167092467773511653200135520501835613755923379660654822573513614401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03AtanP3 * (q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (4486803810167092467773511653200135520501835613755923379660654822573513614401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4486803810167092467773511653200135520501835613755923379660654822573513614401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4486803810167092467773511653200135520501835613755923379660654822573513614401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F03AtanP3 * (q11EdgeS000G017082F03AtanDown ^ 2)) = q11EdgeS000G017082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03AtanDown ^ 2) 3 q11EdgeS000G017082F03AtanP3 q11EdgeS000G017082F03AtanP4 q11EdgeS000G017082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f17c90f511e8c510 : q11EdgeS000G017082F03AtanP5 = N3.frac (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanP5_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP5 = N3.frac (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f17c90f511e8c510
  have hBridge2 : q11EdgeS000G017082F03AtanP4 = N3.frac (4486803810167092467773511653200135520501835613755923379660654822573513614401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c8835cb68f8ca7c
  have hBridge3 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge10 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4486803810167092467773511653200135520501835613755923379660654822573513614401 : Int) * (8184351441534963601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03AtanP4 * (q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F03AtanP4 * (q11EdgeS000G017082F03AtanDown ^ 2)) = q11EdgeS000G017082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03AtanDown ^ 2) 4 q11EdgeS000G017082F03AtanP4 q11EdgeS000G017082F03AtanP5 q11EdgeS000G017082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66fbcf14821a973b : q11EdgeS000G017082F03AtanP6 = N3.frac (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanP6_exact : (q11EdgeS000G017082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G017082F03AtanP6 = N3.frac (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66fbcf14821a973b
  have hBridge2 : q11EdgeS000G017082F03AtanP5 = N3.frac (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f17c90f511e8c510
  have hBridge3 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2860830551 : Int) * (2860830551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8184351441534963601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082F03AtanDown ^ 2) = (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanDown) := pow_two q11EdgeS000G017082F03AtanDown
  have hBridge10 : (q11EdgeS000G017082F03AtanDown ^ 2) = N3.frac (8184351441534963601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36721579231625610412669894358758915655025891020324082241656184294396489540357885632223484418001 : Int) * (8184351441534963601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082F03AtanP5 * (q11EdgeS000G017082F03AtanDown ^ 2)) = N3.frac (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082F03AtanP5 * (q11EdgeS000G017082F03AtanDown ^ 2)) = q11EdgeS000G017082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082F03AtanDown ^ 2) 5 q11EdgeS000G017082F03AtanP5 q11EdgeS000G017082F03AtanP6 q11EdgeS000G017082F03AtanP5_exact hBridge19
def q11EdgeS000G017082F03AtanSeries : QI := ⟨((98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Rat) / (45045 * 2 ^ 507)), ((98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G017082F03AtanShifted : QI := ⟨((98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Rat) / (45045 * 2 ^ 507)), ((98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G017082F03AtanPositive : QI := ⟨((563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G017082F03AtanValue : QI := ⟨((860693608361 : Rat) / 549755813888), ((430346804181 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_10019791492ae9b0 : q11EdgeS000G017082F03AtanSeries.lo = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ac888bcafc9888e : q11EdgeS000G017082F03AtanSeries.hi = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanSeries_exact : atser q11EdgeS000G017082F03AtanRatio = q11EdgeS000G017082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082F03AtanRatio q11EdgeS000G017082F03AtanDown q11EdgeS000G017082F03AtanUp q11EdgeS000G017082F03AtanH0 q11EdgeS000G017082F03AtanP6 q11EdgeS000G017082F03AtanSeries
    q11EdgeS000G017082F03AtanDown_exact q11EdgeS000G017082F03AtanUp_exact q11EdgeS000G017082F03AtanH0_exact q11EdgeS000G017082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03AtanDown = N3.frac (2860830551) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082F03AtanUp = N3.frac (5721661103) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082F03AtanH0 = N3.frac (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f3520f8782fde3c
  have hBridge7 : q11EdgeS000G017082F03AtanP6 = N3.frac (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66fbcf14821a973b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2860830551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860830551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2860830551 : Int) * (8737710023022023207304011724039905122960362193028574954905177120966912584278293169480120139593457181134268422378100502997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (24997107779640317337286323084995541718906415723841506446986178015728366181249703385383348482499347023499255935773841992322284661347 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanH0) = N3.frac (24997107779640317337286323084995541718906415723841506446986178015728366181249703385383348482499347023499255935773841992322284661347) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2860830551 : Int) * (300542309919795445613596704182611285023259865474166287189967437379422021949019479096070160057067967550462204181601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) = N3.frac (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) / (13 : Rat)) = N3.frac (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((24997107779640317337286323084995541718906415723841506446986178015728366181249703385383348482499347023499255935773841992322284661347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanH0) - ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) / (13 : Rat))) = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((24997107779640317337286323084995541718906415723841506446986178015728366181249703385383348482499347023499255935773841992322284661347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (859800622086661170482036392318523847151910568760645015647298785550229899113947490292143377930719945051838907893524092892151 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (98213859284114905132881388463222167187543708095486218856878723778285491893928772204987822306445745458659136792364824359429699493465229194370274580636785199 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanH0) + ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) / (13 : Rat))) = N3.frac (98213859284114905132881388463222167187543708095486218856878723778285491893928772204987822306445745458659136792364824359429699493465229194370274580636785199) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5721661103 : Int) * 549755813888 - (2860830551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G017082F03AtanUp - q11EdgeS000G017082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((98213859284114905132881388463222167187543708095486218856878723778285491893928772204987822306445745458659136792364824359429699493465229194370274580636785199 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanH0) + ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F03AtanUp - q11EdgeS000G017082F03AtanDown)) = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082F03AtanSeries.lo = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10019791492ae9b0
  have hBridge52 : q11EdgeS000G017082F03AtanSeries.hi = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ac888bcafc9888e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanH0) - ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) / (13 : Rat))) = q11EdgeS000G017082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanH0) + ((q11EdgeS000G017082F03AtanDown * q11EdgeS000G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G017082F03AtanUp - q11EdgeS000G017082F03AtanDown)) = q11EdgeS000G017082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e54898c1a5dd1c67 : q11EdgeS000G017082F03AtanShifted.lo = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_944a4799dcdaf402 : q11EdgeS000G017082F03AtanShifted.hi = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanShifted_exact : atanS q11EdgeS000G017082F03AtanReduced = q11EdgeS000G017082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082F03AtanReduced q11EdgeS000G017082F03AtanRatio q11EdgeS000G017082F03AtanIndex q11EdgeS000G017082F03AtanSeries q11EdgeS000G017082F03AtanShifted
    q11EdgeS000G017082F03AtanIndex_exact q11EdgeS000G017082F03AtanRatio_exact q11EdgeS000G017082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03AtanSeries.lo = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10019791492ae9b0
  have hBridge5 : q11EdgeS000G017082F03AtanSeries.hi = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ac888bcafc9888e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082F03AtanSeries.lo) = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082F03AtanSeries.hi) = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082F03AtanShifted.lo = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e54898c1a5dd1c67
  have hBridge17 : q11EdgeS000G017082F03AtanShifted.hi = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_944a4799dcdaf402
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082F03AtanSeries.lo) = q11EdgeS000G017082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082F03AtanSeries.hi) = q11EdgeS000G017082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e64d138ac2fd590e : q11EdgeS000G017082F03AtanPositive.lo = N3.frac (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b1d4b4290281ec7 : q11EdgeS000G017082F03AtanPositive.hi = N3.frac (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082F03AtanPositive_exact : atanP q11EdgeS000G017082F03AtanMagnitude = q11EdgeS000G017082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082F03AtanMagnitude q11EdgeS000G017082F03AtanReduced q11EdgeS000G017082F03AtanShifted q11EdgeS000G017082F03AtanPositive
    q11EdgeS000G017082F03AtanReduced_exact q11EdgeS000G017082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03AtanMagnitude = N3.frac (7383754461358741054989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (7383754461358741054989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345330728833741054988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082F03AtanShifted.lo = N3.frac (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e54898c1a5dd1c67
  have hBridge24 : q11EdgeS000G017082F03AtanShifted.hi = N3.frac (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_944a4799dcdaf402
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (98213859301280330358587427289221196388719632929769129420397232749287777690599288559374582848232755762918779839349004548927228952489332473724954855492966959 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F03AtanShifted.hi) = N3.frac (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (98213859284114905132881388457263748876483146184045706658111353517522751652417502246552041722582652257799480684640270750369810274255985562668152616894178769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F03AtanShifted.lo) = N3.frac (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082F03AtanPositive.lo = N3.frac (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e64d138ac2fd590e
  have hBridge46 : q11EdgeS000G017082F03AtanPositive.hi = N3.frac (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b1d4b4290281ec7
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082F03AtanShifted.hi) = q11EdgeS000G017082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082F03AtanShifted.lo) = q11EdgeS000G017082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082F03AtanValue_exact : atanI q11EdgeS000G017082F03AtanArgument = q11EdgeS000G017082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082F03AtanArgument q11EdgeS000G017082F03AtanMagnitude q11EdgeS000G017082F03AtanPositive q11EdgeS000G017082F03AtanValue
    q11EdgeS000G017082F03AtanMagnitude_exact q11EdgeS000G017082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03AtanArgument = N3.frac (7383754461358741054989) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (7383754461358741054989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383754461358741054989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082F03AtanPositive.lo = N3.frac (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e64d138ac2fd590e
  have hBridge10 : q11EdgeS000G017082F03AtanPositive.hi = N3.frac (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b1d4b4290281ec7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721387216722 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8995061842315076011516357937271768114121738833387924456936422179568932660321167334844214284599061618521488888172148964549240783974057264352242164788305742201263275114496 rfl
  have hInt13 : (563589926779330363083015678718156601495379531267225205701369555385430568307224632773964710811760388453293372296102580190585444771499018662402493920843775969403470940726221 : Int) * 1099511627776 < ((1721387216722 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 350989996587083631348698802935773163066539005707651756798617434451022734476027869102452908051388127734168185639479080035963921621078207213399670738686894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G017082F03AtanPositive.lo) = N3.frac (1721387216722) 1099511627776 := root129_rdn_cert (1721387216722 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721387216724 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8995063821353863980206660228746781016711357040252769035640674272738442540738181820284218562599830561798530136938595941407511392893565745881899575101247210190240871350271 rfl
  have hInt17 : (563589926779657767588174560134265185751637021995176768834641898247535581815854196992588680139981541432437242001156935040672208167144350058241561850762233172491388220087347 : Int) * 1099511627776 ≤ (1721387216724 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 350989994608044843380008500644298150163949387500786912219913182357853224595610854617012903773387358790891144390712633059105651012158698731870013328373952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G017082F03AtanPositive.hi) = N3.frac (1721387216724) 1099511627776 := root129_rup_cert (1721387216724 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082F03AtanValue.lo = N3.frac (860693608361) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G017082F03AtanValue.hi = N3.frac (430346804181) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721387216722 : Int) * 549755813888 = (860693608361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082F03AtanPositive.lo) = q11EdgeS000G017082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721387216724 : Int) * 274877906944 = (430346804181 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082F03AtanPositive.hi) = q11EdgeS000G017082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082F03 : EV := ⟨⟨((5091794469403 : Rat) / 1099511627776), ((2545897234705 : Rat) / 549755813888)⟩, ⟨((1952701939179 : Rat) / 1099511627776), ((488175484795 : Rat) / 274877906944)⟩, ⟨((860693608361 : Rat) / 549755813888), ((430346804181 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G017082F03AtU_exact : edge q11EdgeS000G017082F03U q11EdgeS000G017082Y = q11EdgeS000G017082F03 := by
  refine q11Edge082_exact q11EdgeS000G017082F03U q11EdgeS000G017082Y q11EdgeS000G017082F03LogArgument q11EdgeS000G017082F03AtanArgument q11EdgeS000G017082F03LogValue q11EdgeS000G017082F03AtanValue q11EdgeS000G017082F03
    q11EdgeS000G017082F03LogArgument_exact q11EdgeS000G017082F03AtanArgument_exact q11EdgeS000G017082F03LogValue_exact q11EdgeS000G017082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082F03U = N3.frac (7383754461358741054989) (1250225225792208805000) := rfl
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
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (7383754461358741054989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7383754461358741054989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082F03LogValue.lo = N3.frac (1952701939179) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G017082F03LogValue.hi = N3.frac (488175484795) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952701939179 : Int) * (1099511627776 : Int) = (1952701939179 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) = N3.frac (1952701939179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (488175484795 : Int) * (274877906944 : Int) = (488175484795 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) = N3.frac (488175484795) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082F03AtanValue.lo = N3.frac (860693608361) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G017082F03AtanValue.hi = N3.frac (430346804181) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952701939179 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853190311403 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) - (1 : Rat)) = N3.frac (853190311403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7383754461358741054989 : Int) * (853190311403 : Int) * (1374637173097408642324029767680000 : Int) = (6299747768209954811202105656739567 : Int) * 1250225225792208805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) - (1 : Rat))) = N3.frac (6299747768209954811202105656739567) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (860693608361 : Int) * (2147870582964701003631296512 : Int) = (103347065605125523879765625 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.lo) = N3.frac (103347065605125523879765625) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6299747768209954811202105656739567 : Int) * 2147870582964701003631296512 + (103347065605125523879765625 : Int) * 1374637173097408642324029767680000) * (1374637173097408642324029767680000 : Int) = (6365889890197235146485155656739567 : Int) * 1374637173097408642324029767680000 * 2147870582964701003631296512 := rfl
  have hBridge57 : ((q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.lo)) = N3.frac (6365889890197235146485155656739567) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((488175484795 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213297577851 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) - (1 : Rat)) = N3.frac (213297577851) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7383754461358741054989 : Int) * (213297577851 : Int) * (343659293274352160581007441920000 : Int) = (1574936942054334641415866099448639 : Int) * 1250225225792208805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) - (1 : Rat))) = N3.frac (1574936942054334641415866099448639) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (63172664204844147165626368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (430346804181 : Int) * (63172664204844147165626368 : Int) = (3039619576624870530703125 : Int) * 250045045158441761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.hi) = N3.frac (3039619576624870530703125) (63172664204844147165626368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (63172664204844147165626368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343659293274352160581007441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1574936942054334641415866099448639 : Int) * 63172664204844147165626368 + (3039619576624870530703125 : Int) * 343659293274352160581007441920000) * (343659293274352160581007441920000 : Int) = (1591472472551173937102891099448639 : Int) * 343659293274352160581007441920000 * 63172664204844147165626368 := rfl
  have hBridge77 : ((q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.hi)) = N3.frac (1591472472551173937102891099448639) (343659293274352160581007441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374637173097408642324029767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5091794469403 : Int) * 1374637173097408642324029767680000 ≤ (6365889890197235146485155656739567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384217629981541441492658780372992 rfl
  have hInt80 : (6365889890197235146485155656739567 : Int) * 1099511627776 < ((5091794469403 : Int)+1) * 1374637173097408642324029767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990419543115867200831370987307007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.lo))) = N3.frac (5091794469403) 1099511627776 := root129_rdn_cert (5091794469403 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343659293274352160581007441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5091794469410 : Int)-1) * 343659293274352160581007441920000 < (1591472472551173937102891099448639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84853289922881456708578772516863 rfl
  have hInt84 : (1591472472551173937102891099448639 : Int) * 1099511627776 ≤ (5091794469410 : Int) * 343659293274352160581007441920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258806003351470703872428669403136 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.hi))) = N3.frac (5091794469410) 1099511627776 := root129_rup_cert (5091794469410 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082F03.g.lo = N3.frac (5091794469403) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5091794469403 : Int) * 1099511627776 = (5091794469403 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.lo))) = q11EdgeS000G017082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082F03.g.hi = N3.frac (2545897234705) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5091794469410 : Int) * 549755813888 = (2545897234705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082F03AtanValue.hi))) = q11EdgeS000G017082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082F03.l.lo = N3.frac (1952701939179) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952701939179 : Int) * 1099511627776 = (1952701939179 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.lo) = q11EdgeS000G017082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082F03.l.hi = N3.frac (488175484795) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (488175484795 : Int) * 274877906944 = (488175484795 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082F03LogValue.hi) = q11EdgeS000G017082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082F03.a.lo = N3.frac (860693608361) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860693608361 : Int) * 549755813888 = (860693608361 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G017082F03AtanValue.lo = q11EdgeS000G017082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082F03.a.hi = N3.frac (430346804181) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430346804181 : Int) * 274877906944 = (430346804181 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G017082F03AtanValue.hi = q11EdgeS000G017082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082F03_exact : edge (q11EdgeS000G017082X + frequencyEdge 3) q11EdgeS000G017082Y = q11EdgeS000G017082F03 := by
  rw [q11EdgeS000G017082F03U_exact]
  exact q11EdgeS000G017082F03AtU_exact

end Li2Lean.P0.Q11Data
end
