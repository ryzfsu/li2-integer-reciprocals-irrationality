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
def q11EdgeS000G017082E0U : Rat := ((3007966171086010237489 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082E0LogArgument : Rat := ((9049336869618985753336198730190914181025121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082E0AtanArgument : Rat := ((3007966171086010237489 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082E0U_exact : q11EdgeS000G017082X = q11EdgeS000G017082E0U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082E0U = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007966171086010237489 : Int) * 1250225225792208805000 = (3007966171086010237489 : Int) * 1250225225792208805000 := rfl
  have hBridge6 : q11EdgeS000G017082X = q11EdgeS000G017082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G017082E0LogArgument_exact : q11EdgeS000G017082E0U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082E0LogArgument := by
  have hBridge1 : q11EdgeS000G017082E0U = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007966171086010237489 : Int) * (3007966171086010237489 : Int) * (1563063115207179488583807040719528025000000 : Int) = (9047860486397833010460573730190914181025121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082E0U * q11EdgeS000G017082E0U) = N3.frac (9047860486397833010460573730190914181025121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0U ^ 2) = (q11EdgeS000G017082E0U * q11EdgeS000G017082E0U) := pow_two q11EdgeS000G017082E0U
  have hBridge8 : (q11EdgeS000G017082E0U ^ 2) = N3.frac (9047860486397833010460573730190914181025121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9047860486397833010460573730190914181025121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (9049336869618985753336198730190914181025121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082E0U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (9049336869618985753336198730190914181025121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082E0LogArgument = N3.frac (9049336869618985753336198730190914181025121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9049336869618985753336198730190914181025121 : Int) * 1563063115207179488583807040719528025000000 = (9049336869618985753336198730190914181025121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082E0U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082E0AtanArgument_exact : q11EdgeS000G017082E0U / q11EdgeS000G017082Y = q11EdgeS000G017082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G017082E0U = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007966171086010237489 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (3007966171086010237489 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082E0U / q11EdgeS000G017082Y) = N3.frac (3007966171086010237489) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082E0AtanArgument = N3.frac (3007966171086010237489) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007966171086010237489 : Int) * 38423732525000000000 = (3007966171086010237489 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082E0U / q11EdgeS000G017082Y) = q11EdgeS000G017082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082E0LogK : Int := 3
def q11EdgeS000G017082E0LogDown : Rat := ((397850661587 : Rat) / 549755813888)
def q11EdgeS000G017082E0LogUp : Rat := ((795701323175 : Rat) / 1099511627776)
def q11EdgeS000G017082E0LogY : Rat := ((-151905152301 : Rat) / 947606475475)
theorem q11EdgeS000G017082E0LogK_exact : logRed q11EdgeS000G017082E0LogArgument = q11EdgeS000G017082E0LogK := by
  have hBridge1 : q11EdgeS000G017082E0LogArgument = N3.frac (9049336869618985753336198730190914181025121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (327084141085532876919348861250591611421281 : Int) * 9049336869618985753336198730190914181025121 + (-1893650069914576236449967355178129383084655 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082E0LogArgument.num = (9049336869618985753336198730190914181025121 : Int) ∧ q11EdgeS000G017082E0LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (327084141085532876919348861250591611421281) (-1893650069914576236449967355178129383084655) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9049336869618985753336198730190914181025121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9049336869618985753336198730190914181025121 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9049336869618985753336198730190914181025121 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9049336869618985753336198730190914181025121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (9049336869618985753336198730190914181025121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082E0LogArgument / pow2z (2 : Int)) = N3.frac (9049336869618985753336198730190914181025121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6252252460828717954335228162878112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252252460828717954335228162878112099999999 rfl
  have hInt41 : (4 : Int) * 6252252460828717954335228162878112100000000 < (9049336869618985753336198730190914181025121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139000765542085442667683539060294143075362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G017082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9049336869618985753336198730190914181025121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G017082E0LogDown_exact : rdn (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK) = q11EdgeS000G017082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogArgument = N3.frac (9049336869618985753336198730190914181025121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12504504921657435908670456325756224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9049336869618985753336198730190914181025121 : Int) * 1 * (12504504921657435908670456325756224200000000 : Int) = (9049336869618985753336198730190914181025121 : Int) * 1563063115207179488583807040719528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK) = N3.frac (9049336869618985753336198730190914181025121) (12504504921657435908670456325756224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12504504921657435908670456325756224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795701323174 : Int) * 12504504921657435908670456325756224200000000 ≤ (9049336869618985753336198730190914181025121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526344879654370889830314318253112257360896 rfl
  have hInt18 : (9049336869618985753336198730190914181025121 : Int) * 1099511627776 < ((795701323174 : Int)+1) * 12504504921657435908670456325756224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978160042003065018840142007503111942639103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK)) = N3.frac (795701323174) 1099511627776 := root129_rdn_cert (795701323174 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082E0LogDown = N3.frac (397850661587) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795701323174 : Int) * 549755813888 = (397850661587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK)) = q11EdgeS000G017082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082E0LogUp_exact : rup (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK) = q11EdgeS000G017082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogArgument = N3.frac (9049336869618985753336198730190914181025121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12504504921657435908670456325756224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9049336869618985753336198730190914181025121 : Int) * 1 * (12504504921657435908670456325756224200000000 : Int) = (9049336869618985753336198730190914181025121 : Int) * 1563063115207179488583807040719528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK) = N3.frac (9049336869618985753336198730190914181025121) (12504504921657435908670456325756224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12504504921657435908670456325756224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795701323175 : Int)-1) * 12504504921657435908670456325756224200000000 < (9049336869618985753336198730190914181025121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526344879654370889830314318253112257360895 rfl
  have hInt18 : (9049336869618985753336198730190914181025121 : Int) * 1099511627776 ≤ (795701323175 : Int) * 12504504921657435908670456325756224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2978160042003065018840142007503111942639104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK)) = N3.frac (795701323175) 1099511627776 := root129_rup_cert (795701323175 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082E0LogUp = N3.frac (795701323175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795701323175 : Int) * 1099511627776 = (795701323175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082E0LogArgument / pow2z q11EdgeS000G017082E0LogK)) = q11EdgeS000G017082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082E0LogY_exact : logCoordinate q11EdgeS000G017082E0LogDown = q11EdgeS000G017082E0LogY := by
  have hBridge1 : q11EdgeS000G017082E0LogDown = N3.frac (397850661587) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397850661587 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151905152301 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082E0LogDown - (1 : Rat)) = N3.frac (-151905152301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397850661587 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947606475475 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082E0LogDown + (1 : Rat)) = N3.frac (947606475475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151905152301 : Int) * 549755813888 * (947606475475 : Int) = (-151905152301 : Int) * 549755813888 * (947606475475 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082E0LogDown - (1 : Rat)) / (q11EdgeS000G017082E0LogDown + (1 : Rat))) = N3.frac (-151905152301) (947606475475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082E0LogDown = ((q11EdgeS000G017082E0LogDown - (1 : Rat)) / (q11EdgeS000G017082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082E0LogDown = N3.frac (-151905152301) (947606475475) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt23 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151905152301 : Int) * 947606475475 = (-151905152301 : Int) * 947606475475 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082E0LogDown = q11EdgeS000G017082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082E0LogH0 : Rat := ((6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876 : Rat) / 6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875)
def q11EdgeS000G017082E0LogH1 : Rat := ((7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203 : Rat) / 21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625)
def q11EdgeS000G017082E0LogH2 : Rat := ((1622743331890723152188375189989826014121310093904294040934413026036838176 : Rat) / 7964541949449001428065508687068926417306971990700503747767287766357421875)
def q11EdgeS000G017082E0LogH3 : Rat := ((9050617875322197020210253440457007528195080074407 : Rat) / 62087304347045455717459693638122731092258873828125)
def q11EdgeS000G017082E0LogH4 : Rat := ((10085214933643979591583284 : Rat) / 88897845203853025871086875)
def q11EdgeS000G017082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082E0LogP1 : Rat := ((23075175295590005594601 : Rat) / 897958032362151776475625)
def q11EdgeS000G017082E0LogP2 : Rat := ((532463714922207302066245667766250479560349201 : Rat) / 806328627883707217109866151144451053146219140625)
def q11EdgeS000G017082E0LogP3 : Rat := ((12286693560370997354233768761955540191835039258161494522399200263801 : Rat) / 724049268131727402551409880642629674300633817336409431615207978759765625)
def q11EdgeS000G017082E0LogP4 : Rat := ((283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401 : Rat) / 650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625)
def q11EdgeS000G017082E0LogP5 : Rat := ((6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001 : Rat) / 583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625)
def q11EdgeS000G017082E0LogP6 : Rat := ((150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601 : Rat) / 524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625)
theorem q11EdgeS000G017082E0LogH6_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 6 0 = q11EdgeS000G017082E0LogH6 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082E0LogH5_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 5 1 = q11EdgeS000G017082E0LogH5 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23075175295590005594601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897958032362151776475625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH6)) = q11EdgeS000G017082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 5 0 q11EdgeS000G017082E0LogH6 q11EdgeS000G017082E0LogH5 q11EdgeS000G017082E0LogH6_exact hBridge32
theorem q11EdgeS000G017082E0LogH4_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 4 2 = q11EdgeS000G017082E0LogH4 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH4 = N3.frac (10085214933643979591583284) (88897845203853025871086875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9877538355983669541231875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23075175295590005594601 : Int) * (1 : Int) * (9877538355983669541231875 : Int) = (23075175295590005594601 : Int) * 897958032362151776475625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH5) = N3.frac (23075175295590005594601) (9877538355983669541231875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9877538355983669541231875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88897845203853025871086875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9877538355983669541231875 + (23075175295590005594601 : Int) * 9) * (88897845203853025871086875 : Int) = (10085214933643979591583284 : Int) * 9 * 9877538355983669541231875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH5)) = N3.frac (10085214933643979591583284) (88897845203853025871086875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88897845203853025871086875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88897845203853025871086875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10085214933643979591583284 : Int) * 88897845203853025871086875 = (10085214933643979591583284 : Int) * 88897845203853025871086875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH5)) = q11EdgeS000G017082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 4 1 q11EdgeS000G017082E0LogH5 q11EdgeS000G017082E0LogH4 q11EdgeS000G017082E0LogH5_exact hBridge32
theorem q11EdgeS000G017082E0LogH3_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 3 3 = q11EdgeS000G017082E0LogH3 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH3 = N3.frac (9050617875322197020210253440457007528195080074407) (62087304347045455717459693638122731092258873828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E0LogH4 = N3.frac (10085214933643979591583284) (88897845203853025871086875) := rfl
  have hInt19 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88897845203853025871086875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8869614906720779388208527662588961584608410546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23075175295590005594601 : Int) * (10085214933643979591583284 : Int) * (8869614906720779388208527662588961584608410546875 : Int) = (25857566943059661714532253981149420512381361076 : Int) * 897958032362151776475625 * 88897845203853025871086875 := rfl
  have hBridge23 : ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH4) = N3.frac (25857566943059661714532253981149420512381361076) (8869614906720779388208527662588961584608410546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8869614906720779388208527662588961584608410546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62087304347045455717459693638122731092258873828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8869614906720779388208527662588961584608410546875 + (25857566943059661714532253981149420512381361076 : Int) * 7) * (62087304347045455717459693638122731092258873828125 : Int) = (9050617875322197020210253440457007528195080074407 : Int) * 7 * 8869614906720779388208527662588961584608410546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH4)) = N3.frac (9050617875322197020210253440457007528195080074407) (62087304347045455717459693638122731092258873828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62087304347045455717459693638122731092258873828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62087304347045455717459693638122731092258873828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9050617875322197020210253440457007528195080074407 : Int) * 62087304347045455717459693638122731092258873828125 = (9050617875322197020210253440457007528195080074407 : Int) * 62087304347045455717459693638122731092258873828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH4)) = q11EdgeS000G017082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 3 2 q11EdgeS000G017082E0LogH4 q11EdgeS000G017082E0LogH3 q11EdgeS000G017082E0LogH4_exact hBridge32
theorem q11EdgeS000G017082E0LogH2_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 2 4 = q11EdgeS000G017082E0LogH2 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH2 = N3.frac (1622743331890723152188375189989826014121310093904294040934413026036838176) (7964541949449001428065508687068926417306971990700503747767287766357421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E0LogH3 = N3.frac (9050617875322197020210253440457007528195080074407) (62087304347045455717459693638122731092258873828125) := rfl
  have hInt19 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62087304347045455717459693638122731092258873828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23075175295590005594601 : Int) * (9050617875322197020210253440457007528195080074407 : Int) * (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) = (29834942000922866575273452576040730659915695764193291380955472765353801 : Int) * 897958032362151776475625 * 62087304347045455717459693638122731092258873828125 := rfl
  have hBridge23 : ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH3) = N3.frac (29834942000922866575273452576040730659915695764193291380955472765353801) (7964541949449001428065508687068926417306971990700503747767287766357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7964541949449001428065508687068926417306971990700503747767287766357421875 + (29834942000922866575273452576040730659915695764193291380955472765353801 : Int) * 5) * (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) = (1622743331890723152188375189989826014121310093904294040934413026036838176 : Int) * 5 * 7964541949449001428065508687068926417306971990700503747767287766357421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH3)) = N3.frac (1622743331890723152188375189989826014121310093904294040934413026036838176) (7964541949449001428065508687068926417306971990700503747767287766357421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1622743331890723152188375189989826014121310093904294040934413026036838176 : Int) * 7964541949449001428065508687068926417306971990700503747767287766357421875 = (1622743331890723152188375189989826014121310093904294040934413026036838176 : Int) * 7964541949449001428065508687068926417306971990700503747767287766357421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH3)) = q11EdgeS000G017082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 2 3 q11EdgeS000G017082E0LogH3 q11EdgeS000G017082E0LogH2 q11EdgeS000G017082E0LogH3_exact hBridge32
theorem q11EdgeS000G017082E0LogH1_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 1 5 = q11EdgeS000G017082E0LogH1 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH1 = N3.frac (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203) (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E0LogH2 = N3.frac (1622743331890723152188375189989826014121310093904294040934413026036838176) (7964541949449001428065508687068926417306971990700503747767287766357421875) := rfl
  have hInt19 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7964541949449001428065508687068926417306971990700503747767287766357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7151824417593041822518487101026458533626876814376741817599809586081492749789979626686248779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23075175295590005594601 : Int) * (1622743331890723152188375189989826014121310093904294040934413026036838176 : Int) * (7151824417593041822518487101026458533626876814376741817599809586081492749789979626686248779296875 : Int) = (37445086843128228165478714369206943860730399452496677332284592324940089429817846322560896287776 : Int) * 897958032362151776475625 * 7964541949449001428065508687068926417306971990700503747767287766357421875 := rfl
  have hBridge23 : ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH2) = N3.frac (37445086843128228165478714369206943860730399452496677332284592324940089429817846322560896287776) (7151824417593041822518487101026458533626876814376741817599809586081492749789979626686248779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7151824417593041822518487101026458533626876814376741817599809586081492749789979626686248779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7151824417593041822518487101026458533626876814376741817599809586081492749789979626686248779296875 + (37445086843128228165478714369206943860730399452496677332284592324940089429817846322560896287776 : Int) * 3) * (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 : Int) = (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203 : Int) * 3 * 7151824417593041822518487101026458533626876814376741817599809586081492749789979626686248779296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH2)) = N3.frac (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203) (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203 : Int) * 21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 = (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203 : Int) * 21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH2)) = q11EdgeS000G017082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 1 4 q11EdgeS000G017082E0LogH2 q11EdgeS000G017082E0LogH1 q11EdgeS000G017082E0LogH2_exact hBridge32
theorem q11EdgeS000G017082E0LogH0_exact : hsum (q11EdgeS000G017082E0LogY ^ 2) 0 6 = q11EdgeS000G017082E0LogH0 := by
  have hBridge1 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt2 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge6 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge8 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E0LogH0 = N3.frac (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876) (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E0LogH1 = N3.frac (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203) (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625) := rfl
  have hInt19 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23075175295590005594601 : Int) * (7264159678122426507014923244134079365209068012734231849596663363056313018079433165653931468160203 : Int) * (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) = (55873919315943887656763710687302741707292424032885864327381797350612307072706365610193324920554694311550016823513288001 : Int) * 897958032362151776475625 * 21455473252779125467555461303079375600880630443130225452799428758244478249369938880058746337890625 := rfl
  have hBridge23 : ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH1) = N3.frac (55873919315943887656763710687302741707292424032885864327381797350612307072706365610193324920554694311550016823513288001) (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 + (55873919315943887656763710687302741707292424032885864327381797350612307072706365610193324920554694311550016823513288001 : Int) * 1) * (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) = (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876 : Int) * 1 * 6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH1)) = N3.frac (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876) (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876 : Int) * 6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 = (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876 : Int) * 6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082E0LogY ^ 2) * q11EdgeS000G017082E0LogH1)) = q11EdgeS000G017082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 0 5 q11EdgeS000G017082E0LogH1 q11EdgeS000G017082E0LogH0 q11EdgeS000G017082E0LogH1_exact hBridge32
theorem q11EdgeS000G017082E0LogP0_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082E0LogP0 := by
  have hBridge1 : q11EdgeS000G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082E0LogP1_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082E0LogP1 := by
  have hBridge1 : q11EdgeS000G017082E0LogP1 = N3.frac (23075175295590005594601) (897958032362151776475625) := rfl
  have hBridge2 : q11EdgeS000G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt4 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge8 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge10 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23075175295590005594601 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 1 * 897958032362151776475625 := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogP0 * (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23075175295590005594601 : Int) * 897958032362151776475625 = (23075175295590005594601 : Int) * 897958032362151776475625 := rfl
  have hBridge19 : (q11EdgeS000G017082E0LogP0 * (q11EdgeS000G017082E0LogY ^ 2)) = q11EdgeS000G017082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 0 q11EdgeS000G017082E0LogP0 q11EdgeS000G017082E0LogP1 q11EdgeS000G017082E0LogP0_exact hBridge19
theorem q11EdgeS000G017082E0LogP2_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082E0LogP2 := by
  have hBridge1 : q11EdgeS000G017082E0LogP2 = N3.frac (532463714922207302066245667766250479560349201) (806328627883707217109866151144451053146219140625) := rfl
  have hBridge2 : q11EdgeS000G017082E0LogP1 = N3.frac (23075175295590005594601) (897958032362151776475625) := rfl
  have hBridge3 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt4 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge8 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge10 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge9.trans hBridge8
  have hInt11 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806328627883707217109866151144451053146219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23075175295590005594601 : Int) * (23075175295590005594601 : Int) * (806328627883707217109866151144451053146219140625 : Int) = (532463714922207302066245667766250479560349201 : Int) * 897958032362151776475625 * 897958032362151776475625 := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogP1 * (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (532463714922207302066245667766250479560349201) (806328627883707217109866151144451053146219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806328627883707217109866151144451053146219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806328627883707217109866151144451053146219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532463714922207302066245667766250479560349201 : Int) * 806328627883707217109866151144451053146219140625 = (532463714922207302066245667766250479560349201 : Int) * 806328627883707217109866151144451053146219140625 := rfl
  have hBridge19 : (q11EdgeS000G017082E0LogP1 * (q11EdgeS000G017082E0LogY ^ 2)) = q11EdgeS000G017082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 1 q11EdgeS000G017082E0LogP1 q11EdgeS000G017082E0LogP2 q11EdgeS000G017082E0LogP1_exact hBridge19
theorem q11EdgeS000G017082E0LogP3_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082E0LogP3 := by
  have hBridge1 : q11EdgeS000G017082E0LogP3 = N3.frac (12286693560370997354233768761955540191835039258161494522399200263801) (724049268131727402551409880642629674300633817336409431615207978759765625) := rfl
  have hBridge2 : q11EdgeS000G017082E0LogP2 = N3.frac (532463714922207302066245667766250479560349201) (806328627883707217109866151144451053146219140625) := rfl
  have hBridge3 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt4 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge8 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge10 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge9.trans hBridge8
  have hInt11 : (806328627883707217109866151144451053146219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724049268131727402551409880642629674300633817336409431615207978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532463714922207302066245667766250479560349201 : Int) * (23075175295590005594601 : Int) * (724049268131727402551409880642629674300633817336409431615207978759765625 : Int) = (12286693560370997354233768761955540191835039258161494522399200263801 : Int) * 806328627883707217109866151144451053146219140625 * 897958032362151776475625 := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogP2 * (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (12286693560370997354233768761955540191835039258161494522399200263801) (724049268131727402551409880642629674300633817336409431615207978759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724049268131727402551409880642629674300633817336409431615207978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724049268131727402551409880642629674300633817336409431615207978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12286693560370997354233768761955540191835039258161494522399200263801 : Int) * 724049268131727402551409880642629674300633817336409431615207978759765625 = (12286693560370997354233768761955540191835039258161494522399200263801 : Int) * 724049268131727402551409880642629674300633817336409431615207978759765625 := rfl
  have hBridge19 : (q11EdgeS000G017082E0LogP2 * (q11EdgeS000G017082E0LogY ^ 2)) = q11EdgeS000G017082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 2 q11EdgeS000G017082E0LogP2 q11EdgeS000G017082E0LogP3 q11EdgeS000G017082E0LogP2_exact hBridge19
theorem q11EdgeS000G017082E0LogP4_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082E0LogP4 := by
  have hBridge1 : q11EdgeS000G017082E0LogP4 = N3.frac (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401) (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625) := rfl
  have hBridge2 : q11EdgeS000G017082E0LogP3 = N3.frac (12286693560370997354233768761955540191835039258161494522399200263801) (724049268131727402551409880642629674300633817336409431615207978759765625) := rfl
  have hBridge3 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt4 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge8 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge10 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge9.trans hBridge8
  have hInt11 : (724049268131727402551409880642629674300633817336409431615207978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12286693560370997354233768761955540191835039258161494522399200263801 : Int) * (23075175295590005594601 : Int) * (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 : Int) = (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401 : Int) * 724049268131727402551409880642629674300633817336409431615207978759765625 * 897958032362151776475625 := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogP3 * (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401) (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401 : Int) * 650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 = (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401 : Int) * 650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 := rfl
  have hBridge19 : (q11EdgeS000G017082E0LogP3 * (q11EdgeS000G017082E0LogY ^ 2)) = q11EdgeS000G017082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 3 q11EdgeS000G017082E0LogP3 q11EdgeS000G017082E0LogP4 q11EdgeS000G017082E0LogP3_exact hBridge19
theorem q11EdgeS000G017082E0LogP5_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082E0LogP5 := by
  have hBridge1 : q11EdgeS000G017082E0LogP5 = N3.frac (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001) (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625) := rfl
  have hBridge2 : q11EdgeS000G017082E0LogP4 = N3.frac (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401) (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625) := rfl
  have hBridge3 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt4 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge8 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge10 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge9.trans hBridge8
  have hInt11 : (650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283517607708757647122692392574759309486162176723693031466361600572789262661025785061338401 : Int) * (23075175295590005594601 : Int) * (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 : Int) = (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001 : Int) * 650165856144821983865317009184223503056988801306976528872709962371044795435452693335113525390625 * 897958032362151776475625 := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogP4 * (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001) (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001 : Int) * 583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 = (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001 : Int) * 583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 := rfl
  have hBridge19 : (q11EdgeS000G017082E0LogP4 * (q11EdgeS000G017082E0LogY ^ 2)) = q11EdgeS000G017082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 4 q11EdgeS000G017082E0LogP4 q11EdgeS000G017082E0LogP5 q11EdgeS000G017082E0LogP4_exact hBridge19
theorem q11EdgeS000G017082E0LogP6_exact : (q11EdgeS000G017082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082E0LogP6 := by
  have hBridge1 : q11EdgeS000G017082E0LogP6 = N3.frac (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601) (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625) := rfl
  have hBridge2 : q11EdgeS000G017082E0LogP5 = N3.frac (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001) (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625) := rfl
  have hBridge3 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hInt4 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge8 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge10 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge9.trans hBridge8
  have hInt11 : (583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6542218497265902988743937947851157320707438788435828775715623778188795522072990745902762816213711081538879573001 : Int) * (23075175295590005594601 : Int) * (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 : Int) = (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601 : Int) * 583821652892858175428678744612740118008215903173927898983642786060695340643711403031532124840629569899349308013916015625 * 897958032362151776475625 := rfl
  have hBridge15 : (q11EdgeS000G017082E0LogP5 * (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601) (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601 : Int) * 524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 = (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601 : Int) * 524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 := rfl
  have hBridge19 : (q11EdgeS000G017082E0LogP5 * (q11EdgeS000G017082E0LogY ^ 2)) = q11EdgeS000G017082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0LogY ^ 2) 5 q11EdgeS000G017082E0LogP5 q11EdgeS000G017082E0LogP6 q11EdgeS000G017082E0LogP5_exact hBridge19
def q11EdgeS000G017082E0LogPositive : QI := ⟨((1930790851233 : Rat) / 1099511627776), ((482697712861 : Rat) / 274877906944)⟩
theorem q11EdgeS000G017082E0LogPositive_exact : logPos q11EdgeS000G017082E0LogArgument q11EdgeS000G017082E0LogK = q11EdgeS000G017082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082E0LogArgument q11EdgeS000G017082E0LogK q11EdgeS000G017082E0LogDown q11EdgeS000G017082E0LogUp q11EdgeS000G017082E0LogY q11EdgeS000G017082E0LogH0 q11EdgeS000G017082E0LogP6 q11EdgeS000G017082E0LogPositive
    q11EdgeS000G017082E0LogDown_exact q11EdgeS000G017082E0LogUp_exact q11EdgeS000G017082E0LogY_exact q11EdgeS000G017082E0LogH0_exact q11EdgeS000G017082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0LogDown = N3.frac (397850661587) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082E0LogUp = N3.frac (795701323175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082E0LogY = N3.frac (-151905152301) (947606475475) := rfl
  have hBridge7 : q11EdgeS000G017082E0LogH0 = N3.frac (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876) (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875) := rfl
  have hBridge8 : q11EdgeS000G017082E0LogP6 = N3.frac (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601) (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397850661587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397850661586 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947606475475 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947606475474 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151905152301 : Int) * 1 < (0 : Int) * 947606475475 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151905152300 rfl
  have hBridge16 : q11EdgeS000G017082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082E0LogY) = N3.frac (151905152301) (947606475475) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151905152301) (947606475475))
  have hInt18 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151905152301 : Int) * (6477912101137383817372229901427444039797667358946092753147452444018261054153531798957046698167479963204392404976589459876 : Int) * (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) = (-984028224315765204102621352784322104166619365385242654515736160618748621856369056557616691642300221415929104270136492242015108574676 : Int) * 947606475475 * 6422038181821439929715466190740141298090374934913206888820070646667648747080825433346853373246925268892842388153076171875 := rfl
  have hBridge22 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0) = N3.frac (-984028224315765204102621352784322104166619365385242654515736160618748621856369056557616691642300221415929104270136492242015108574676) (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-984028224315765204102621352784322104166619365385242654515736160618748621856369056557616691642300221415929104270136492242015108574676 : Int) * (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) = (-1968056448631530408205242705568644208333238730770485309031472321237497243712738113115233383284600442831858208540272984484030217149352 : Int) * 1 * 6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) = N3.frac (-1968056448631530408205242705568644208333238730770485309031472321237497243712738113115233383284600442831858208540272984484030217149352) (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496780176676109916771526274599490127743771141229807313027651010891362870504086845687244490102747109855475483396775937832810563421160495369136333465576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151905152301 : Int) * (150962838646462135206219809800945073863002853258889154330578149951524976753281197683455736134097981468902528395044993646862787990967601 : Int) * (496780176676109916771526274599490127743771141229807313027651010891362870504086845687244490102747109855475483396775937832810563421160495369136333465576171875 : Int) = (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * 947606475475 * 524247342682090082803131421477467956877324906114722340434786390822033307511560666171316709999656421306786325279227786328894982397556304931640625 := rfl
  have hBridge32 : ((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) = N3.frac (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901) (496780176676109916771526274599490127743771141229807313027651010891362870504086845687244490102747109855475483396775937832810563421160495369136333465576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947606475475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151905152301 : Int) * (-151905152301 : Int) * (897958032362151776475625 : Int) = (23075175295590005594601 : Int) * 947606475475 * 947606475475 := rfl
  have hBridge37 : (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) = N3.frac (23075175295590005594601) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082E0LogY ^ 2) = (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogY) := pow_two q11EdgeS000G017082E0LogY
  have hBridge39 : (q11EdgeS000G017082E0LogY ^ 2) = N3.frac (23075175295590005594601) (897958032362151776475625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897958032362151776475625 - (23075175295590005594601 : Int) * 1) * (897958032362151776475625 : Int) = (874882857066561770881024 : Int) * 1 * 897958032362151776475625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2)) = N3.frac (874882857066561770881024) (897958032362151776475625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (496780176676109916771526274599490127743771141229807313027651010891362870504086845687244490102747109855475483396775937832810563421160495369136333465576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897958032362151776475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (484014224095875969438917199394570810202693071864487829382601950828863045691416731380900192150142785190477972080264438322727624654192640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874882857066561770881024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * 897958032362151776475625 * (484014224095875969438917199394570810202693071864487829382601950828863045691416731380900192150142785190477972080264438322727624654192640000000000000000000000 : Int) = (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * 496780176676109916771526274599490127743771141229807313027651010891362870504086845687244490102747109855475483396775937832810563421160495369136333465576171875 * (874882857066561770881024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))) = N3.frac (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901) (484014224095875969438917199394570810202693071864487829382601950828863045691416731380900192150142785190477972080264438322727624654192640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (484014224095875969438917199394570810202693071864487829382601950828863045691416731380900192150142785190477972080264438322727624654192640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * (242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 : Int) = (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * 1 * 484014224095875969438917199394570810202693071864487829382601950828863045691416731380900192150142785190477972080264438322727624654192640000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2)))) = N3.frac (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901) (242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G017082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G017082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795701323175 : Int) * 549755813888 - (397850661587 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G017082E0LogUp - q11EdgeS000G017082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795701323174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397850661587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795701323174 : Int) = (1 : Int) * 1099511627776 * (397850661587 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082E0LogUp - q11EdgeS000G017082E0LogDown) / q11EdgeS000G017082E0LogDown) = N3.frac (1) (795701323174) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1968056448631530408205242705568644208333238730770485309031472321237497243712738113115233383284600442831858208540272984484030217149352 : Int) * 242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 - (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * 6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625) * (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 : Int) = (-172181884915152911214811931255768461223044857993304745553396313854174968295566866689270917097285951453167697795360685748608207048621445018125042083658589427 : Int) * 6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 * 242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) = N3.frac (-172181884915152911214811931255768461223044857993304745553396313854174968295566866689270917097285951453167697795360685748608207048621445018125042083658589427) (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-172181884915152911214811931255768461223044857993304745553396313854174968295566866689270917097285951453167697795360685748608207048621445018125042083658589427 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000) * (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 : Int) = (934945327868634797441010151867645050722823438245687685632561661537234591034519377785832303437559230314617986598068376291145298294125223396304724839050910477 : Int) * 532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogK : Rat) * L2.lo)) = N3.frac (934945327868634797441010151867645050722823438245687685632561661537234591034519377785832303437559230314617986598068376291145298294125223396304724839050910477) (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1968056448631530408205242705568644208333238730770485309031472321237497243712738113115233383284600442831858208540272984484030217149352 : Int) * 242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 + (22932032996382119343330474250295813938895142833489111170663567569769217360912664835585031985442222834290314271173286853674269220617407242261599901 : Int) * 6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625) * (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) = (-860909424071259830153653030725571872608716383310830585430221123516276354942911551506275959103559053586109586622416514777228724462273302237042251088537749313 : Int) * 6085564966841691907587104636603789377086911540094386504944277326929234682926560683847551258204133510936263030892418406009674072265625 * 242007112047937984719458599697285405101346535932243914691300975414431522845708365690450096075071392595238986040132219161363812327096320000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) = N3.frac (-860909424071259830153653030725571872608716383310830585430221123516276354942911551506275959103559053586109586622416514777228724462273302237042251088537749313) (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795701323174 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-860909424071259830153653030725571872608716383310830585430221123516276354942911551506275959103559053586109586622416514777228724462273302237042251088537749313 : Int) * 795701323174 + (1 : Int) * 2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000) * (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) = (-860909424067914255432338676658065380616966848605645241837984274518910670024957585033382710117077821188839774766865934545787217294508822237042251088537749313 : Int) * 2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 * 795701323174 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogUp - q11EdgeS000G017082E0LogDown) / q11EdgeS000G017082E0LogDown)) = N3.frac (-860909424067914255432338676658065380616966848605645241837984274518910670024957585033382710117077821188839774766865934545787217294508822237042251088537749313) (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-860909424067914255432338676658065380616966848605645241837984274518910670024957585033382710117077821188839774766865934545787217294508822237042251088537749313 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000) * (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Int) = (4674726639851024287854757973656584132608116766379327332460150038123901175810286569530809632811056463717873500370756731608623195958548883067431589331803928767 : Int) * 2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogUp - q11EdgeS000G017082E0LogDown) / q11EdgeS000G017082E0LogDown)) + ((q11EdgeS000G017082E0LogK : Rat) * L2.hi)) = N3.frac (4674726639851024287854757973656584132608116766379327332460150038123901175810286569530809632811056463717873500370756731608623195958548883067431589331803928767) (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930790851233 : Int) * 532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 ≤ (934945327868634797441010151867645050722823438245687685632561661537234591034519377785832303437559230314617986598068376291145298294125223396304724839050910477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356641707709475319202832671094222736468372673453302276102396736219824667981706548268111663181234317161592137460765728582703281690769519104646189501122609152 rfl
  have hInt115 : (934945327868634797441010151867645050722823438245687685632561661537234591034519377785832303437559230314617986598068376291145298294125223396304724839050910477 : Int) * 1099511627776 < ((1930790851233 : Int)+1) * 532415646505463566382808919334027891222962379050936612320862145911749350260558404518990211365157063709525769288290882155000387119611904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175773938795988247179976248239805154754589705597634336218465409691924682278851856250878548183922746547933631827525153572297105428842384895353810498877390847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogK : Rat) * L2.lo))) = N3.frac (1930790851233) 1099511627776 := root129_rdn_cert (1930790851233 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930790851444 : Int)-1) * 2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 < (4674726639851024287854757973656584132608116766379327332460150038123901175810286569530809632811056463717873500370756731608623195958548883067431589331803928767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134090441701201487054063378376914109037665341090355986925891350600563020597858633694838956980096648462011048372980413265115004946503397734493885076122632191 rfl
  have hInt119 : (4674726639851024287854757973656584132608116766379327332460150038123901175810286569530809632811056463717873500370756731608623195958548883067431589331803928767 : Int) * 1099511627776 ≤ (1930790851444 : Int) * 2662078232527317831914044596670139456114811895254683061604310729558746751302792022594951056825785318547628846441454410775001935598059520000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1527987790826116344859981218293225347077146554164327074678419378958183730704933388900112099845688670085617798068473997509886930651556122265506114923877367808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogUp - q11EdgeS000G017082E0LogDown) / q11EdgeS000G017082E0LogDown)) + ((q11EdgeS000G017082E0LogK : Rat) * L2.hi))) = N3.frac (1930790851444) 1099511627776 := root129_rup_cert (1930790851444 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082E0LogPositive.lo = N3.frac (1930790851233) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082E0LogPositive.hi = N3.frac (482697712861) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930790851233 : Int) * 1099511627776 = (1930790851233 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogK : Rat) * L2.lo))) = q11EdgeS000G017082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930790851444 : Int) * 274877906944 = (482697712861 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082E0LogY * q11EdgeS000G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082E0LogY) * q11EdgeS000G017082E0LogP6) / ((1 : Rat) - (q11EdgeS000G017082E0LogY ^ 2))))) + ((q11EdgeS000G017082E0LogUp - q11EdgeS000G017082E0LogDown) / q11EdgeS000G017082E0LogDown)) + ((q11EdgeS000G017082E0LogK : Rat) * L2.hi))) = q11EdgeS000G017082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082E0LogValue : QI := ⟨((1930790851233 : Rat) / 1099511627776), ((482697712861 : Rat) / 274877906944)⟩
theorem q11EdgeS000G017082E0LogValue_exact : logI q11EdgeS000G017082E0LogArgument = q11EdgeS000G017082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082E0LogArgument q11EdgeS000G017082E0LogK q11EdgeS000G017082E0LogPositive q11EdgeS000G017082E0LogValue q11EdgeS000G017082E0LogK_exact q11EdgeS000G017082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0LogArgument = N3.frac (9049336869618985753336198730190914181025121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (9049336869618985753336198730190914181025121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9049336869618985753336198730190914181025120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082E0LogPositive.lo = N3.frac (1930790851233) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082E0LogPositive.hi = N3.frac (482697712861) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G017082E0LogValue.lo = N3.frac (1930790851233) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082E0LogValue.hi = N3.frac (482697712861) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930790851233 : Int) * 1099511627776 = (1930790851233 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082E0LogPositive.lo = q11EdgeS000G017082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482697712861 : Int) * 274877906944 = (482697712861 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G017082E0LogPositive.hi = q11EdgeS000G017082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082E0AtanMagnitude : Rat := ((3007966171086010237489 : Rat) / 38423732525000000000)
def q11EdgeS000G017082E0AtanReduced : Rat := ((38423732525000000000 : Rat) / 3007966171086010237489)
def q11EdgeS000G017082E0AtanRatio : Rat := ((38423732525000000000 : Rat) / 3007966171086010237489)
def q11EdgeS000G017082E0AtanDown : Rat := ((14045151537 : Rat) / 1099511627776)
def q11EdgeS000G017082E0AtanUp : Rat := ((7022575769 : Rat) / 549755813888)
def q11EdgeS000G017082E0AtanIndex : Nat := 0
theorem q11EdgeS000G017082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082E0AtanArgument = q11EdgeS000G017082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082E0AtanArgument = N3.frac (3007966171086010237489) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (3007966171086010237489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007966171086010237489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082E0AtanMagnitude = N3.frac (3007966171086010237489) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007966171086010237489 : Int) * 38423732525000000000 = (3007966171086010237489 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082E0AtanArgument = q11EdgeS000G017082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082E0AtanMagnitude = q11EdgeS000G017082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G017082E0AtanMagnitude = N3.frac (3007966171086010237489) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (3007966171086010237489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2969542438561010237488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (3007966171086010237489 : Int) = (38423732525000000000 : Int) * 1 * (3007966171086010237489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082E0AtanMagnitude) = N3.frac (38423732525000000000) (3007966171086010237489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082E0AtanReduced = N3.frac (38423732525000000000) (3007966171086010237489) := rfl
  have hInt14 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 3007966171086010237489 = (38423732525000000000 : Int) * 3007966171086010237489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082E0AtanMagnitude) = q11EdgeS000G017082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082E0AtanIndex_exact : atIdx q11EdgeS000G017082E0AtanReduced = q11EdgeS000G017082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G017082E0AtanReduced = N3.frac (38423732525000000000) (3007966171086010237489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007966171086010237489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007966171086010237488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 3007966171086010237489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2700576310886010237488 rfl
  have hBridge13 : q11EdgeS000G017082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082E0AtanIndex]
theorem q11EdgeS000G017082E0AtanRatio_exact : (q11EdgeS000G017082E0AtanReduced - (q11EdgeS000G017082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082E0AtanReduced * ((q11EdgeS000G017082E0AtanIndex : Rat) / 4)) = q11EdgeS000G017082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G017082E0AtanReduced = N3.frac (38423732525000000000) (3007966171086010237489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 3007966171086010237489) * (3007966171086010237489 : Int) = (38423732525000000000 : Int) * 3007966171086010237489 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082E0AtanReduced - ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (3007966171086010237489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007966171086010237489 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082E0AtanReduced * ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082E0AtanReduced * ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (3007966171086010237489 : Int) = (38423732525000000000 : Int) * 3007966171086010237489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082E0AtanReduced - ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082E0AtanReduced * ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (3007966171086010237489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082E0AtanRatio = N3.frac (38423732525000000000) (3007966171086010237489) := rfl
  have hInt35 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007966171086010237489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 3007966171086010237489 = (38423732525000000000 : Int) * 3007966171086010237489 := rfl
  have hBridge38 : ((q11EdgeS000G017082E0AtanReduced - ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082E0AtanReduced * ((q11EdgeS000G017082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082E0AtanDown_exact : rdn q11EdgeS000G017082E0AtanRatio = q11EdgeS000G017082E0AtanDown := by
  have hBridge1 : q11EdgeS000G017082E0AtanRatio = N3.frac (38423732525000000000) (3007966171086010237489) := rfl
  have hInt2 : 0 < (3007966171086010237489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14045151537 : Int) * 3007966171086010237489 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2719702968133636629407 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((14045151537 : Int)+1) * 3007966171086010237489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288263202952373608081 rfl
  have hBridge5 : (rdn q11EdgeS000G017082E0AtanRatio) = N3.frac (14045151537) 1099511627776 := root129_rdn_cert (14045151537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14045151537 : Int) * 1099511627776 = (14045151537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082E0AtanRatio) = q11EdgeS000G017082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082E0AtanUp_exact : rup q11EdgeS000G017082E0AtanRatio = q11EdgeS000G017082E0AtanUp := by
  have hBridge1 : q11EdgeS000G017082E0AtanRatio = N3.frac (38423732525000000000) (3007966171086010237489) := rfl
  have hInt2 : 0 < (3007966171086010237489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14045151538 : Int)-1) * 3007966171086010237489 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2719702968133636629406 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (14045151538 : Int) * 3007966171086010237489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288263202952373608082 rfl
  have hBridge5 : (rup q11EdgeS000G017082E0AtanRatio) = N3.frac (14045151538) 1099511627776 := root129_rup_cert (14045151538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082E0AtanUp = N3.frac (7022575769) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14045151538 : Int) * 549755813888 = (7022575769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082E0AtanRatio) = q11EdgeS000G017082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082E0AtanH0 : Rat := ((994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G017082E0AtanH1 : Rat := ((822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G017082E0AtanH2 : Rat := ((136031369225456935394626348577281895399197316948391017366240718725366706557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G017082E0AtanH3 : Rat := ((16074477951571299054836919456354992262549261884231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G017082E0AtanH4 : Rat := ((13296408619225645280606615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082E0AtanP1 : Rat := ((197266281697293462369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082E0AtanP2 : Rat := ((38913985894675937660510332040548019092161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082E0AtanP3 : Rat := ((7676417303463647881553726498242900040279161856218259796389409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082E0AtanP4 : Rat := ((1514298298211037836409101735455179882854874225031059166369343267202252966611649921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082E0AtanP5 : Rat := ((298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082E0AtanP6 : Rat := ((58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082E0AtanH6_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 6 0 = q11EdgeS000G017082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082E0AtanH5_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 5 1 = q11EdgeS000G017082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-197266281697293462369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH6)) = q11EdgeS000G017082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E0AtanDown ^ 2) 5 0 q11EdgeS000G017082E0AtanH6 q11EdgeS000G017082E0AtanH5 q11EdgeS000G017082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_41fbf2d215892638 : q11EdgeS000G017082E0AtanH4 = N3.frac (13296408619225645280606615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanH4_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 4 2 = q11EdgeS000G017082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH4 = N3.frac (13296408619225645280606615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41fbf2d215892638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-197266281697293462369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-197266281697293462369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH5) = N3.frac (-197266281697293462369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-197266281697293462369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296408619225645280606615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH5)) = N3.frac (13296408619225645280606615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296408619225645280606615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296408619225645280606615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH5)) = q11EdgeS000G017082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E0AtanDown ^ 2) 4 1 q11EdgeS000G017082E0AtanH5 q11EdgeS000G017082E0AtanH4 q11EdgeS000G017082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d87ccf5002c7fb9 : q11EdgeS000G017082E0AtanH3 = N3.frac (16074477951571299054836919456354992262549261884231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanH3_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 3 3 = q11EdgeS000G017082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH3 = N3.frac (16074477951571299054836919456354992262549261884231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d87ccf5002c7fb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E0AtanH4 = N3.frac (13296408619225645280606615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41fbf2d215892638
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-197266281697293462369 : Int) * (13296408619225645280606615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-291437009804720771944814789160136237999441215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH4) = N3.frac (-291437009804720771944814789160136237999441215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-291437009804720771944814789160136237999441215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074477951571299054836919456354992262549261884231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH4)) = N3.frac (16074477951571299054836919456354992262549261884231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074477951571299054836919456354992262549261884231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074477951571299054836919456354992262549261884231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH4)) = q11EdgeS000G017082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E0AtanDown ^ 2) 3 2 q11EdgeS000G017082E0AtanH4 q11EdgeS000G017082E0AtanH3 q11EdgeS000G017082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eaa1d0a55013cbfe : q11EdgeS000G017082E0AtanH2 = N3.frac (136031369225456935394626348577281895399197316948391017366240718725366706557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanH2_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 2 4 = q11EdgeS000G017082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH2 = N3.frac (136031369225456935394626348577281895399197316948391017366240718725366706557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eaa1d0a55013cbfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E0AtanH3 = N3.frac (16074477951571299054836919456354992262549261884231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d87ccf5002c7fb9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-197266281697293462369 : Int) * (16074477951571299054836919456354992262549261884231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-3170952495731596657511795984566063903788622206328481824591754833003239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH3) = N3.frac (-3170952495731596657511795984566063903788622206328481824591754833003239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-3170952495731596657511795984566063903788622206328481824591754833003239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136031369225456935394626348577281895399197316948391017366240718725366706557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH3)) = N3.frac (136031369225456935394626348577281895399197316948391017366240718725366706557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136031369225456935394626348577281895399197316948391017366240718725366706557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136031369225456935394626348577281895399197316948391017366240718725366706557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH3)) = q11EdgeS000G017082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E0AtanDown ^ 2) 2 3 q11EdgeS000G017082E0AtanH3 q11EdgeS000G017082E0AtanH2 q11EdgeS000G017082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7c7821408ed5d9d : q11EdgeS000G017082E0AtanH1 = N3.frac (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanH1_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 1 5 = q11EdgeS000G017082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH1 = N3.frac (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7c7821408ed5d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E0AtanH2 = N3.frac (136031369225456935394626348577281895399197316948391017366240718725366706557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eaa1d0a55013cbfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-197266281697293462369 : Int) * (136031369225456935394626348577281895399197316948391017366240718725366706557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-26834402401297524608969907425872992550519455117432553488003379316684548657239707761328945053533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH2) = N3.frac (-26834402401297524608969907425872992550519455117432553488003379316684548657239707761328945053533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-26834402401297524608969907425872992550519455117432553488003379316684548657239707761328945053533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH2)) = N3.frac (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH2)) = q11EdgeS000G017082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E0AtanDown ^ 2) 1 4 q11EdgeS000G017082E0AtanH2 q11EdgeS000G017082E0AtanH1 q11EdgeS000G017082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26090524bbea0bb2 : q11EdgeS000G017082E0AtanH0 = N3.frac (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanH0_exact : hsum (-q11EdgeS000G017082E0AtanDown ^ 2) 0 6 = q11EdgeS000G017082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge8 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (-197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E0AtanH0 = N3.frac (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26090524bbea0bb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E0AtanH1 = N3.frac (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7c7821408ed5d9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-197266281697293462369 : Int) * (822274505622346489148256447152999945144389682741959018769147008873604540779574892635556416635421161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-54069011419533506483615715840174786988893255054758229933833625924738113784845085588220177999048212911239923973406596803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH1) = N3.frac (-54069011419533506483615715840174786988893255054758229933833625924738113784845085588220177999048212911239923973406596803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-54069011419533506483615715840174786988893255054758229933833625924738113784845085588220177999048212911239923973406596803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH1)) = N3.frac (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082E0AtanDown ^ 2)) * q11EdgeS000G017082E0AtanH1)) = q11EdgeS000G017082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E0AtanDown ^ 2) 0 5 q11EdgeS000G017082E0AtanH1 q11EdgeS000G017082E0AtanH0 q11EdgeS000G017082E0AtanH1_exact hBridge33
theorem q11EdgeS000G017082E0AtanP0_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c444d34b9e03cbff : q11EdgeS000G017082E0AtanP1 = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanP1_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP1 = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c444d34b9e03cbff
  have hBridge2 : q11EdgeS000G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge10 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (197266281697293462369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0AtanP0 * (q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197266281697293462369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (197266281697293462369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E0AtanP0 * (q11EdgeS000G017082E0AtanDown ^ 2)) = q11EdgeS000G017082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0AtanDown ^ 2) 0 q11EdgeS000G017082E0AtanP0 q11EdgeS000G017082E0AtanP1 q11EdgeS000G017082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a69bd22a9b5aa846 : q11EdgeS000G017082E0AtanP2 = N3.frac (38913985894675937660510332040548019092161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanP2_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP2 = N3.frac (38913985894675937660510332040548019092161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a69bd22a9b5aa846
  have hBridge2 : q11EdgeS000G017082E0AtanP1 = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c444d34b9e03cbff
  have hBridge3 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge10 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197266281697293462369 : Int) * (197266281697293462369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38913985894675937660510332040548019092161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0AtanP1 * (q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (38913985894675937660510332040548019092161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38913985894675937660510332040548019092161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38913985894675937660510332040548019092161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E0AtanP1 * (q11EdgeS000G017082E0AtanDown ^ 2)) = q11EdgeS000G017082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0AtanDown ^ 2) 1 q11EdgeS000G017082E0AtanP1 q11EdgeS000G017082E0AtanP2 q11EdgeS000G017082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61991a718c298fda : q11EdgeS000G017082E0AtanP3 = N3.frac (7676417303463647881553726498242900040279161856218259796389409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanP3_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP3 = N3.frac (7676417303463647881553726498242900040279161856218259796389409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61991a718c298fda
  have hBridge2 : q11EdgeS000G017082E0AtanP2 = N3.frac (38913985894675937660510332040548019092161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a69bd22a9b5aa846
  have hBridge3 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge10 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38913985894675937660510332040548019092161 : Int) * (197266281697293462369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7676417303463647881553726498242900040279161856218259796389409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0AtanP2 * (q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (7676417303463647881553726498242900040279161856218259796389409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7676417303463647881553726498242900040279161856218259796389409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7676417303463647881553726498242900040279161856218259796389409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E0AtanP2 * (q11EdgeS000G017082E0AtanDown ^ 2)) = q11EdgeS000G017082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0AtanDown ^ 2) 2 q11EdgeS000G017082E0AtanP2 q11EdgeS000G017082E0AtanP3 q11EdgeS000G017082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_107748862c93eda6 : q11EdgeS000G017082E0AtanP4 = N3.frac (1514298298211037836409101735455179882854874225031059166369343267202252966611649921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanP4_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP4 = N3.frac (1514298298211037836409101735455179882854874225031059166369343267202252966611649921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_107748862c93eda6
  have hBridge2 : q11EdgeS000G017082E0AtanP3 = N3.frac (7676417303463647881553726498242900040279161856218259796389409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61991a718c298fda
  have hBridge3 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge10 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7676417303463647881553726498242900040279161856218259796389409 : Int) * (197266281697293462369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1514298298211037836409101735455179882854874225031059166369343267202252966611649921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0AtanP3 * (q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (1514298298211037836409101735455179882854874225031059166369343267202252966611649921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1514298298211037836409101735455179882854874225031059166369343267202252966611649921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1514298298211037836409101735455179882854874225031059166369343267202252966611649921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E0AtanP3 * (q11EdgeS000G017082E0AtanDown ^ 2)) = q11EdgeS000G017082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0AtanDown ^ 2) 3 q11EdgeS000G017082E0AtanP3 q11EdgeS000G017082E0AtanP4 q11EdgeS000G017082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f5b83a7f5f860a0 : q11EdgeS000G017082E0AtanP5 = N3.frac (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanP5_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP5 = N3.frac (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f5b83a7f5f860a0
  have hBridge2 : q11EdgeS000G017082E0AtanP4 = N3.frac (1514298298211037836409101735455179882854874225031059166369343267202252966611649921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_107748862c93eda6
  have hBridge3 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge10 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1514298298211037836409101735455179882854874225031059166369343267202252966611649921 : Int) * (197266281697293462369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0AtanP4 * (q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E0AtanP4 * (q11EdgeS000G017082E0AtanDown ^ 2)) = q11EdgeS000G017082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0AtanDown ^ 2) 4 q11EdgeS000G017082E0AtanP4 q11EdgeS000G017082E0AtanP5 q11EdgeS000G017082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f7dafbaf09e92ac : q11EdgeS000G017082E0AtanP6 = N3.frac (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanP6_exact : (q11EdgeS000G017082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G017082E0AtanP6 = N3.frac (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f7dafbaf09e92ac
  have hBridge2 : q11EdgeS000G017082E0AtanP5 = N3.frac (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f5b83a7f5f860a0
  have hBridge3 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14045151537 : Int) * (14045151537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (197266281697293462369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E0AtanDown ^ 2) = (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanDown) := pow_two q11EdgeS000G017082E0AtanDown
  have hBridge10 : (q11EdgeS000G017082E0AtanDown ^ 2) = N3.frac (197266281697293462369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298719994668630690557768945506454336737505767826225219960563511414351887388835042075652928625815322849 : Int) * (197266281697293462369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E0AtanP5 * (q11EdgeS000G017082E0AtanDown ^ 2)) = N3.frac (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E0AtanP5 * (q11EdgeS000G017082E0AtanDown ^ 2)) = q11EdgeS000G017082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E0AtanDown ^ 2) 5 q11EdgeS000G017082E0AtanP5 q11EdgeS000G017082E0AtanP6 q11EdgeS000G017082E0AtanP5_exact hBridge19
def q11EdgeS000G017082E0AtanSeries : QI := ⟨((219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Rat) / (5005 * 2 ^ 520)), ((219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G017082E0AtanShifted : QI := ⟨((219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Rat) / (5005 * 2 ^ 520)), ((219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G017082E0AtanPositive : QI := ⟨((510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923 : Rat) / (95462799072265625 * 2 ^ 520)), ((510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G017082E0AtanValue : QI := ⟨((214133054813 : Rat) / 137438953472), ((856532219253 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b6ff410dc127192e : q11EdgeS000G017082E0AtanSeries.lo = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed369b87562ce179 : q11EdgeS000G017082E0AtanSeries.hi = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanSeries_exact : atser q11EdgeS000G017082E0AtanRatio = q11EdgeS000G017082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082E0AtanRatio q11EdgeS000G017082E0AtanDown q11EdgeS000G017082E0AtanUp q11EdgeS000G017082E0AtanH0 q11EdgeS000G017082E0AtanP6 q11EdgeS000G017082E0AtanSeries
    q11EdgeS000G017082E0AtanDown_exact q11EdgeS000G017082E0AtanUp_exact q11EdgeS000G017082E0AtanH0_exact q11EdgeS000G017082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0AtanDown = N3.frac (14045151537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082E0AtanUp = N3.frac (7022575769) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082E0AtanH0 = N3.frac (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26090524bbea0bb2
  have hBridge7 : q11EdgeS000G017082E0AtanP6 = N3.frac (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f7dafbaf09e92ac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14045151537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14045151537 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14045151537 : Int) * (994112134052040273511045265505319396829947836984196294209870018642224596362699014846825240834854016889911481285534378352957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (13962455567531363485489557797288609808062054790248410026331460092903059442702766677844273350882045058491964201171469909990373537044909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanH0) = N3.frac (13962455567531363485489557797288609808062054790248410026331460092903059442702766677844273350882045058491964201171469909990373537044909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14045151537 : Int) * (58927382616916103050131610588552052328631064735619735758683756906900187360964169428233346959100856369086154273952767369281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) = N3.frac (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) / (13 : Rat)) = N3.frac (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13962455567531363485489557797288609808062054790248410026331460092903059442702766677844273350882045058491964201171469909990373537044909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanH0) - ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) / (13 : Rat))) = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13962455567531363485489557797288609808062054790248410026331460092903059442702766677844273350882045058491964201171469909990373537044909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (827644018533366286954606378510087332367977027977436030338611029417883532418433878046880004237269668970286638986226829682060483734897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (219434449530539047378933280584885795495521370084009134094305387595904687186053321548564456286901184421653571843794628633398897528705394993576077545414329489137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanH0) + ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) / (13 : Rat))) = N3.frac (219434449530539047378933280584885795495521370084009134094305387595904687186053321548564456286901184421653571843794628633398897528705394993576077545414329489137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7022575769 : Int) * 1099511627776 - (14045151537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082E0AtanUp - q11EdgeS000G017082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((219434449530539047378933280584885795495521370084009134094305387595904687186053321548564456286901184421653571843794628633398897528705394993576077545414329489137 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanH0) + ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G017082E0AtanUp - q11EdgeS000G017082E0AtanDown)) = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082E0AtanSeries.lo = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ff410dc127192e
  have hBridge52 : q11EdgeS000G017082E0AtanSeries.hi = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed369b87562ce179
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanH0) - ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) / (13 : Rat))) = q11EdgeS000G017082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanH0) + ((q11EdgeS000G017082E0AtanDown * q11EdgeS000G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G017082E0AtanUp - q11EdgeS000G017082E0AtanDown)) = q11EdgeS000G017082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b4da94e84f95cde5 : q11EdgeS000G017082E0AtanShifted.lo = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3494f6a8f71d0582 : q11EdgeS000G017082E0AtanShifted.hi = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanShifted_exact : atanS q11EdgeS000G017082E0AtanReduced = q11EdgeS000G017082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082E0AtanReduced q11EdgeS000G017082E0AtanRatio q11EdgeS000G017082E0AtanIndex q11EdgeS000G017082E0AtanSeries q11EdgeS000G017082E0AtanShifted
    q11EdgeS000G017082E0AtanIndex_exact q11EdgeS000G017082E0AtanRatio_exact q11EdgeS000G017082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0AtanSeries.lo = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ff410dc127192e
  have hBridge5 : q11EdgeS000G017082E0AtanSeries.hi = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed369b87562ce179
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082E0AtanSeries.lo) = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082E0AtanSeries.hi) = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082E0AtanShifted.lo = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4da94e84f95cde5
  have hBridge17 : q11EdgeS000G017082E0AtanShifted.hi = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3494f6a8f71d0582
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082E0AtanSeries.lo) = q11EdgeS000G017082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082E0AtanSeries.hi) = q11EdgeS000G017082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_52b789b687fd9ca5 : q11EdgeS000G017082E0AtanPositive.lo = N3.frac (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3df674ff95bfc9ca : q11EdgeS000G017082E0AtanPositive.hi = N3.frac (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E0AtanPositive_exact : atanP q11EdgeS000G017082E0AtanMagnitude = q11EdgeS000G017082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082E0AtanMagnitude q11EdgeS000G017082E0AtanReduced q11EdgeS000G017082E0AtanShifted q11EdgeS000G017082E0AtanPositive
    q11EdgeS000G017082E0AtanReduced_exact q11EdgeS000G017082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0AtanMagnitude = N3.frac (3007966171086010237489) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (3007966171086010237489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2969542438561010237488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082E0AtanShifted.lo = N3.frac (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4da94e84f95cde5
  have hBridge24 : q11EdgeS000G017082E0AtanShifted.hi = N3.frac (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3494f6a8f71d0582
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (219434449546163398873264821702950689630636167444280867798343568205954767768978307101357383215603316467486349159449562423661537676297112111850915413372311820017 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082E0AtanShifted.hi) = N3.frac (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (219434449530539047378932643298991524803480415037097681327059464253593144560309960818071804516581222227567475746191365935753790407993375598917222358841853618447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082E0AtanShifted.lo) = N3.frac (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082E0AtanPositive.lo = N3.frac (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52b789b687fd9ca5
  have hBridge46 : q11EdgeS000G017082E0AtanPositive.hi = N3.frac (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3df674ff95bfc9ca
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082E0AtanShifted.hi) = q11EdgeS000G017082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082E0AtanShifted.lo) = q11EdgeS000G017082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082E0AtanValue_exact : atanI q11EdgeS000G017082E0AtanArgument = q11EdgeS000G017082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082E0AtanArgument q11EdgeS000G017082E0AtanMagnitude q11EdgeS000G017082E0AtanPositive q11EdgeS000G017082E0AtanValue
    q11EdgeS000G017082E0AtanMagnitude_exact q11EdgeS000G017082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0AtanArgument = N3.frac (3007966171086010237489) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (3007966171086010237489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007966171086010237489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082E0AtanPositive.lo = N3.frac (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52b789b687fd9ca5
  have hBridge10 : q11EdgeS000G017082E0AtanPositive.hi = N3.frac (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3df674ff95bfc9ca
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1713064438504 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164780876667082076458120342098455478354857441516100373189122628786383280864703940665115954819970543737562993961032399359033656600630702273147858793629382648901416527748661248 rfl
  have hInt13 : (510511797325783771299942805235119553284235305608148173042832057308360352284628491797860462301494049382776809803730015227911316043456112348194830596377331692000146297731499923 : Int) * 1099511627776 < ((1713064438504 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 162885523183321724730199946553987196782028427292810412238154837160039712155403982278699381421852462393240763120136363748988990779612425571490326818067154951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G017082E0AtanPositive.lo) = N3.frac (1713064438504) 1099511627776 := root129_rdn_cert (1713064438504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1713064438506 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164780878468460524647093589479345826417729047744880325648963411086555216565224964420280191648234880486369668892779048860849951983439366724076185560801140927319828135344603135 rfl
  have hInt17 : (510511797326081782156194101452586735803878455673678742483718896472052916908341347524414277910115365636288284430596063022388038138270215298274236989988799295822374396200138861 : Int) * 1099511627776 ≤ (1713064438506 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162885521381943276541226699173096848719156821064030459778314054859867776454882958523535144593588125644434088188389714247172695396803761120562000050895396672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G017082E0AtanPositive.hi) = N3.frac (1713064438506) 1099511627776 := root129_rup_cert (1713064438506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082E0AtanValue.lo = N3.frac (214133054813) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G017082E0AtanValue.hi = N3.frac (856532219253) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713064438504 : Int) * 137438953472 = (214133054813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082E0AtanPositive.lo) = q11EdgeS000G017082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713064438506 : Int) * 549755813888 = (856532219253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082E0AtanPositive.hi) = q11EdgeS000G017082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082E0 : EV := ⟨⟨((-270027081795 : Rat) / 1099511627776), ((-270027081541 : Rat) / 1099511627776)⟩, ⟨((1930790851233 : Rat) / 2199023255552), ((482697712861 : Rat) / 549755813888)⟩, ⟨((214133054813 : Rat) / 137438953472), ((856532219253 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G017082E0AtU_exact : edge q11EdgeS000G017082E0U q11EdgeS000G017082Y = q11EdgeS000G017082E0 := by
  refine q11Edge082_exact q11EdgeS000G017082E0U q11EdgeS000G017082Y q11EdgeS000G017082E0LogArgument q11EdgeS000G017082E0AtanArgument q11EdgeS000G017082E0LogValue q11EdgeS000G017082E0AtanValue q11EdgeS000G017082E0
    q11EdgeS000G017082E0LogArgument_exact q11EdgeS000G017082E0AtanArgument_exact q11EdgeS000G017082E0LogValue_exact q11EdgeS000G017082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E0U = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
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
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (3007966171086010237489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007966171086010237489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082E0LogValue.lo = N3.frac (1930790851233) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082E0LogValue.hi = N3.frac (482697712861) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930790851233 : Int) * (2199023255552 : Int) = (1930790851233 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) = N3.frac (1930790851233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482697712861 : Int) * (549755813888 : Int) = (482697712861 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) = N3.frac (482697712861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082E0AtanValue.lo = N3.frac (214133054813) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G017082E0AtanValue.hi = N3.frac (856532219253) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930790851233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268232404319 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268232404319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007966171086010237489 : Int) * (-268232404319 : Int) * (2749274346194817284648059535360000 : Int) = (-806833998180617025346722659314991 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) - (1 : Rat))) = N3.frac (-806833998180617025346722659314991) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536967645741175250907824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (214133054813 : Int) * (536967645741175250907824128 : Int) = (25711847571549612165078125 : Int) * 250045045158441761 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.lo) = N3.frac (25711847571549612165078125) (536967645741175250907824128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536967645741175250907824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-806833998180617025346722659314991 : Int) * 536967645741175250907824128 + (25711847571549612165078125 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-675189338614283011061522659314991 : Int) * 2749274346194817284648059535360000 * 536967645741175250907824128 := rfl
  have hBridge57 : ((q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.lo)) = N3.frac (-675189338614283011061522659314991) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482697712861 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67058101027 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67058101027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007966171086010237489 : Int) * (-67058101027 : Int) * (687318586548704321162014883840000 : Int) = (-201708499386484040811893624801203 : Int) * 1250225225792208805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) - (1 : Rat))) = N3.frac (-201708499386484040811893624801203) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (856532219253 : Int) * (2147870582964701003631296512 : Int) = (102847390286318522824453125 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.hi) = N3.frac (102847390286318522824453125) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-201708499386484040811893624801203 : Int) * 2147870582964701003631296512 + (102847390286318522824453125 : Int) * 687318586548704321162014883840000) * (687318586548704321162014883840000 : Int) = (-168797334494862113508068624801203 : Int) * 687318586548704321162014883840000 * 2147870582964701003631296512 := rfl
  have hBridge77 : ((q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.hi)) = N3.frac (-168797334494862113508068624801203) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-270027081795 : Int) * 2749274346194817284648059535360000 ≤ (-675189338614283011061522659314991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51908231343977118150371242409984 rfl
  have hInt80 : (-675189338614283011061522659314991 : Int) * 1099511627776 < ((-270027081795 : Int)+1) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2697366114850840166497688292950015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.lo))) = N3.frac (-270027081795) 1099511627776 := root129_rdn_cert (-270027081795 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687318586548704321162014883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-270027081541 : Int)-1) * 687318586548704321162014883840000 < (-168797334494862113508068624801203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623368952934937866596823148265471 rfl
  have hInt84 : (-168797334494862113508068624801203 : Int) * 1099511627776 ≤ (-270027081541 : Int) * 687318586548704321162014883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63949633613766454565191735574528 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.hi))) = N3.frac (-270027081541) 1099511627776 := root129_rup_cert (-270027081541 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082E0.g.lo = N3.frac (-270027081795) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-270027081795 : Int) * 1099511627776 = (-270027081795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.lo))) = q11EdgeS000G017082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082E0.g.hi = N3.frac (-270027081541) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-270027081541 : Int) * 1099511627776 = (-270027081541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E0AtanValue.hi))) = q11EdgeS000G017082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082E0.l.lo = N3.frac (1930790851233) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930790851233 : Int) * 2199023255552 = (1930790851233 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.lo) = q11EdgeS000G017082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082E0.l.hi = N3.frac (482697712861) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482697712861 : Int) * 549755813888 = (482697712861 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E0LogValue.hi) = q11EdgeS000G017082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082E0.a.lo = N3.frac (214133054813) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214133054813 : Int) * 137438953472 = (214133054813 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G017082E0AtanValue.lo = q11EdgeS000G017082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082E0.a.hi = N3.frac (856532219253) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856532219253 : Int) * 549755813888 = (856532219253 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G017082E0AtanValue.hi = q11EdgeS000G017082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082E0_exact : edge (q11EdgeS000G017082X) q11EdgeS000G017082Y = q11EdgeS000G017082E0 := by
  rw [q11EdgeS000G017082E0U_exact]
  exact q11EdgeS000G017082E0AtU_exact

end Li2Lean.P0.Q11Data
end
