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
def q11EdgeS000G017082E2U : Rat := ((507515719501592627489 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082E2LogArgument : Rat := ((259048588762371990097578163133318718445121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082E2AtanArgument : Rat := ((3996186767729075807 : Rat) / 302549075000000000)
theorem q11EdgeS000G017082E2U_exact : q11EdgeS000G017082X - 2 = q11EdgeS000G017082E2U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 1 - (2 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (507515719501592627489 : Int) * 1250225225792208805000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082X - (2 : Rat)) = N3.frac (507515719501592627489) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082E2U = N3.frac (507515719501592627489) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507515719501592627489 : Int) * 1250225225792208805000 = (507515719501592627489 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X - (2 : Rat)) = q11EdgeS000G017082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082E2LogArgument_exact : q11EdgeS000G017082E2U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082E2LogArgument := by
  have hBridge1 : q11EdgeS000G017082E2U = N3.frac (507515719501592627489) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507515719501592627489 : Int) * (507515719501592627489 : Int) * (1563063115207179488583807040719528025000000 : Int) = (257572205541219247221953163133318718445121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082E2U * q11EdgeS000G017082E2U) = N3.frac (257572205541219247221953163133318718445121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2U ^ 2) = (q11EdgeS000G017082E2U * q11EdgeS000G017082E2U) := pow_two q11EdgeS000G017082E2U
  have hBridge8 : (q11EdgeS000G017082E2U ^ 2) = N3.frac (257572205541219247221953163133318718445121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((257572205541219247221953163133318718445121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (259048588762371990097578163133318718445121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082E2U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (259048588762371990097578163133318718445121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082E2LogArgument = N3.frac (259048588762371990097578163133318718445121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259048588762371990097578163133318718445121 : Int) * 1563063115207179488583807040719528025000000 = (259048588762371990097578163133318718445121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082E2U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082E2AtanArgument_exact : q11EdgeS000G017082E2U / q11EdgeS000G017082Y = q11EdgeS000G017082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G017082E2U = N3.frac (507515719501592627489) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302549075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507515719501592627489 : Int) * 250045045158441761 * (302549075000000000 : Int) = (3996186767729075807 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082E2U / q11EdgeS000G017082Y) = N3.frac (3996186767729075807) (302549075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082E2AtanArgument = N3.frac (3996186767729075807) (302549075000000000) := rfl
  have hInt10 : (302549075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (302549075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996186767729075807 : Int) * 302549075000000000 = (3996186767729075807 : Int) * 302549075000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082E2U / q11EdgeS000G017082Y) = q11EdgeS000G017082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082E2LogK : Int := -3
def q11EdgeS000G017082E2LogDown : Rat := ((1457788531925 : Rat) / 1099511627776)
def q11EdgeS000G017082E2LogUp : Rat := ((728894265963 : Rat) / 549755813888)
def q11EdgeS000G017082E2LogY : Rat := ((358276904149 : Rat) / 2557300159701)
theorem q11EdgeS000G017082E2LogK_exact : logRed q11EdgeS000G017082E2LogArgument = q11EdgeS000G017082E2LogK := by
  have hBridge1 : q11EdgeS000G017082E2LogArgument = N3.frac (259048588762371990097578163133318718445121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (223083781419580355820838774392344075801281 : Int) * 259048588762371990097578163133318718445121 + (-36971980331616946351030425502500468297700 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082E2LogArgument.num = (259048588762371990097578163133318718445121 : Int) ∧ q11EdgeS000G017082E2LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (223083781419580355820838774392344075801281) (-36971980331616946351030425502500468297700) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 259048588762371990097578163133318718445121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (259048588762371990097578163133318718445121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 259048588762371990097578163133318718445121 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195382889400897436072975880089941003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (259048588762371990097578163133318718445121 : Int) * 8 * (195382889400897436072975880089941003125000 : Int) = (259048588762371990097578163133318718445121 : Int) * 1563063115207179488583807040719528025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G017082E2LogArgument / pow2z (-3 : Int)) = N3.frac (259048588762371990097578163133318718445121) (195382889400897436072975880089941003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (195382889400897436072975880089941003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195382889400897436072975880089941003124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (259048588762371990097578163133318718445121 : Int) * 3 ≤ (4 : Int) * 195382889400897436072975880089941003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4385791316473773999169030959807857164637 rfl
  have hBridge43 : (q11EdgeS000G017082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195382889400897436072975880089941003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195382889400897436072975880089941003124999 rfl
  have hInt46 : (2 : Int) * 195382889400897436072975880089941003125000 ≤ (259048588762371990097578163133318718445121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386379987485321098146782729220074149085363 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G017082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 259048588762371990097578163133318718445121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G017082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G017082E2LogDown_exact : rdn (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK) = q11EdgeS000G017082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G017082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G017082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G017082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G017082E2LogArgument = N3.frac (259048588762371990097578163133318718445121) (1563063115207179488583807040719528025000000) := rfl
  have hInt11 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195382889400897436072975880089941003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (259048588762371990097578163133318718445121 : Int) * 8 * (195382889400897436072975880089941003125000 : Int) = (259048588762371990097578163133318718445121 : Int) * 1563063115207179488583807040719528025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK) = N3.frac (259048588762371990097578163133318718445121) (195382889400897436072975880089941003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195382889400897436072975880089941003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1457788531925 : Int) * 195382889400897436072975880089941003125000 ≤ (259048588762371990097578163133318718445121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192331980696673819857404713149639169655896 rfl
  have hInt19 : (259048588762371990097578163133318718445121 : Int) * 1099511627776 < ((1457788531925 : Int)+1) * 195382889400897436072975880089941003125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3050908704223616215571166940301833469103 rfl
  have hBridge20 : (rdn (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK)) = N3.frac (1457788531925) 1099511627776 := root129_rdn_cert (1457788531925 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G017082E2LogDown = N3.frac (1457788531925) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1457788531925 : Int) * 1099511627776 = (1457788531925 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK)) = q11EdgeS000G017082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G017082E2LogUp_exact : rup (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK) = q11EdgeS000G017082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G017082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G017082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G017082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G017082E2LogArgument = N3.frac (259048588762371990097578163133318718445121) (1563063115207179488583807040719528025000000) := rfl
  have hInt18 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195382889400897436072975880089941003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (259048588762371990097578163133318718445121 : Int) * 8 * (195382889400897436072975880089941003125000 : Int) = (259048588762371990097578163133318718445121 : Int) * 1563063115207179488583807040719528025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK) = N3.frac (259048588762371990097578163133318718445121) (195382889400897436072975880089941003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195382889400897436072975880089941003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1457788531926 : Int)-1) * 195382889400897436072975880089941003125000 < (259048588762371990097578163133318718445121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192331980696673819857404713149639169655895 rfl
  have hInt26 : (259048588762371990097578163133318718445121 : Int) * 1099511627776 ≤ (1457788531926 : Int) * 195382889400897436072975880089941003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3050908704223616215571166940301833469104 rfl
  have hBridge27 : (rup (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK)) = N3.frac (1457788531926) 1099511627776 := root129_rup_cert (1457788531926 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G017082E2LogUp = N3.frac (728894265963) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1457788531926 : Int) * 549755813888 = (728894265963 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G017082E2LogArgument / pow2z q11EdgeS000G017082E2LogK)) = q11EdgeS000G017082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G017082E2LogY_exact : logCoordinate q11EdgeS000G017082E2LogDown = q11EdgeS000G017082E2LogY := by
  have hBridge1 : q11EdgeS000G017082E2LogDown = N3.frac (1457788531925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1457788531925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (358276904149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082E2LogDown - (1 : Rat)) = N3.frac (358276904149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1457788531925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2557300159701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082E2LogDown + (1 : Rat)) = N3.frac (2557300159701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358276904149 : Int) * 1099511627776 * (2557300159701 : Int) = (358276904149 : Int) * 1099511627776 * (2557300159701 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082E2LogDown - (1 : Rat)) / (q11EdgeS000G017082E2LogDown + (1 : Rat))) = N3.frac (358276904149) (2557300159701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082E2LogDown = ((q11EdgeS000G017082E2LogDown - (1 : Rat)) / (q11EdgeS000G017082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082E2LogDown = N3.frac (358276904149) (2557300159701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt23 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358276904149 : Int) * 2557300159701 = (358276904149 : Int) * 2557300159701 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082E2LogDown = q11EdgeS000G017082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082E2LogH0 : Rat := ((662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116 : Rat) / 657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055)
def q11EdgeS000G017082E2LogH1 : Rat := ((33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861 : Rat) / 100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055)
def q11EdgeS000G017082E2LogH2 : Rat := ((3120488198613214890257024065798832346213191738044290052851788770867087810976 : Rat) / 15383420944241001602533321531729547497244083154113071355585804848722726951055)
def q11EdgeS000G017082E2LogH3 : Rat := ((68250562819460925391500730513539345647627250231553 : Rat) / 470456537800065223582932506415904475631273188966811)
def q11EdgeS000G017082E2LogH4 : Rat := ((8121431803921520749914580 : Rat) / 71937625174874361148503411)
def q11EdgeS000G017082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082E2LogP1 : Rat := ((128362340046591733414201 : Rat) / 6539784106806760104409401)
def q11EdgeS000G017082E2LogP2 : Rat := ((16476890342236847853576848803219973972228468401 : Rat) / 42768776163642293052993864219627679602843017178801)
def q11EdgeS000G017082E2LogP3 : Rat := ((2115012201020609507029623976807835646034720137291952994009332773162601 : Rat) / 279698562622563665500605846031446318131710602802055842828832815431322308201)
def q11EdgeS000G017082E2LogP4 : Rat := ((271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801 : Rat) / 1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601)
def q11EdgeS000G017082E2LogP5 : Rat := ((34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001 : Rat) / 11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001)
def q11EdgeS000G017082E2LogP6 : Rat := ((4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201 : Rat) / 78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401)
theorem q11EdgeS000G017082E2LogH6_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 6 0 = q11EdgeS000G017082E2LogH6 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082E2LogH5_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 5 1 = q11EdgeS000G017082E2LogH5 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128362340046591733414201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6539784106806760104409401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH6)) = q11EdgeS000G017082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 5 0 q11EdgeS000G017082E2LogH6 q11EdgeS000G017082E2LogH5 q11EdgeS000G017082E2LogH6_exact hBridge32
theorem q11EdgeS000G017082E2LogH4_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 4 2 = q11EdgeS000G017082E2LogH4 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH4 = N3.frac (8121431803921520749914580) (71937625174874361148503411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71937625174874361148503411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128362340046591733414201 : Int) * (1 : Int) * (71937625174874361148503411 : Int) = (128362340046591733414201 : Int) * 6539784106806760104409401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH5) = N3.frac (128362340046591733414201) (71937625174874361148503411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71937625174874361148503411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71937625174874361148503411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71937625174874361148503411 + (128362340046591733414201 : Int) * 9) * (71937625174874361148503411 : Int) = (8121431803921520749914580 : Int) * 9 * 71937625174874361148503411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH5)) = N3.frac (8121431803921520749914580) (71937625174874361148503411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71937625174874361148503411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71937625174874361148503411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8121431803921520749914580 : Int) * 71937625174874361148503411 = (8121431803921520749914580 : Int) * 71937625174874361148503411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH5)) = q11EdgeS000G017082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 4 1 q11EdgeS000G017082E2LogH5 q11EdgeS000G017082E2LogH4 q11EdgeS000G017082E2LogH5_exact hBridge32
theorem q11EdgeS000G017082E2LogH3_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 3 3 = q11EdgeS000G017082E2LogH3 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH3 = N3.frac (68250562819460925391500730513539345647627250231553) (470456537800065223582932506415904475631273188966811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E2LogH4 = N3.frac (8121431803921520749914580) (71937625174874361148503411) := rfl
  have hInt19 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71937625174874361148503411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (470456537800065223582932506415904475631273188966811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128362340046591733414201 : Int) * (8121431803921520749914580 : Int) * (470456537800065223582932506415904475631273188966811 : Int) = (1042485990880179165367515311267277700302508950580 : Int) * 6539784106806760104409401 * 71937625174874361148503411 := rfl
  have hBridge23 : ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH4) = N3.frac (1042485990880179165367515311267277700302508950580) (470456537800065223582932506415904475631273188966811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (470456537800065223582932506415904475631273188966811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470456537800065223582932506415904475631273188966811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 470456537800065223582932506415904475631273188966811 + (1042485990880179165367515311267277700302508950580 : Int) * 7) * (470456537800065223582932506415904475631273188966811 : Int) = (68250562819460925391500730513539345647627250231553 : Int) * 7 * 470456537800065223582932506415904475631273188966811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH4)) = N3.frac (68250562819460925391500730513539345647627250231553) (470456537800065223582932506415904475631273188966811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470456537800065223582932506415904475631273188966811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470456537800065223582932506415904475631273188966811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68250562819460925391500730513539345647627250231553 : Int) * 470456537800065223582932506415904475631273188966811 = (68250562819460925391500730513539345647627250231553 : Int) * 470456537800065223582932506415904475631273188966811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH4)) = q11EdgeS000G017082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 3 2 q11EdgeS000G017082E2LogH4 q11EdgeS000G017082E2LogH3 q11EdgeS000G017082E2LogH4_exact hBridge32
theorem q11EdgeS000G017082E2LogH2_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 2 4 = q11EdgeS000G017082E2LogH2 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH2 = N3.frac (3120488198613214890257024065798832346213191738044290052851788770867087810976) (15383420944241001602533321531729547497244083154113071355585804848722726951055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E2LogH3 = N3.frac (68250562819460925391500730513539345647627250231553) (470456537800065223582932506415904475631273188966811) := rfl
  have hInt19 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470456537800065223582932506415904475631273188966811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3076684188848200320506664306345909499448816630822614271117160969744545390211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128362340046591733414201 : Int) * (68250562819460925391500730513539345647627250231553 : Int) * (3076684188848200320506664306345909499448816630822614271117160969744545390211 : Int) = (8760801953002913950071951890584569352875021444335156346925560224508484153 : Int) * 6539784106806760104409401 * 470456537800065223582932506415904475631273188966811 := rfl
  have hBridge23 : ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH3) = N3.frac (8760801953002913950071951890584569352875021444335156346925560224508484153) (3076684188848200320506664306345909499448816630822614271117160969744545390211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3076684188848200320506664306345909499448816630822614271117160969744545390211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15383420944241001602533321531729547497244083154113071355585804848722726951055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3076684188848200320506664306345909499448816630822614271117160969744545390211 + (8760801953002913950071951890584569352875021444335156346925560224508484153 : Int) * 5) * (15383420944241001602533321531729547497244083154113071355585804848722726951055 : Int) = (3120488198613214890257024065798832346213191738044290052851788770867087810976 : Int) * 5 * 3076684188848200320506664306345909499448816630822614271117160969744545390211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH3)) = N3.frac (3120488198613214890257024065798832346213191738044290052851788770867087810976) (15383420944241001602533321531729547497244083154113071355585804848722726951055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15383420944241001602533321531729547497244083154113071355585804848722726951055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15383420944241001602533321531729547497244083154113071355585804848722726951055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3120488198613214890257024065798832346213191738044290052851788770867087810976 : Int) * 15383420944241001602533321531729547497244083154113071355585804848722726951055 = (3120488198613214890257024065798832346213191738044290052851788770867087810976 : Int) * 15383420944241001602533321531729547497244083154113071355585804848722726951055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH3)) = q11EdgeS000G017082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 2 3 q11EdgeS000G017082E2LogH3 q11EdgeS000G017082E2LogH2 q11EdgeS000G017082E2LogH3_exact hBridge32
theorem q11EdgeS000G017082E2LogH1_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 1 5 = q11EdgeS000G017082E2LogH1 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH1 = N3.frac (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861) (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E2LogH2 = N3.frac (3120488198613214890257024065798832346213191738044290052851788770867087810976) (15383420944241001602533321531729547497244083154113071355585804848722726951055) := rfl
  have hInt19 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15383420944241001602533321531729547497244083154113071355585804848722726951055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128362340046591733414201 : Int) * (3120488198613214890257024065798832346213191738044290052851788770867087810976 : Int) * (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) = (400553167261765972508182021314523876635238683828502841993395015220932635568258338298466899802070176 : Int) * 6539784106806760104409401 * 15383420944241001602533321531729547497244083154113071355585804848722726951055 := rfl
  have hBridge23 : ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH2) = N3.frac (400553167261765972508182021314523876635238683828502841993395015220932635568258338298466899802070176) (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 + (400553167261765972508182021314523876635238683828502841993395015220932635568258338298466899802070176 : Int) * 3) * (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) = (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861 : Int) * 3 * 100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH2)) = N3.frac (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861) (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861 : Int) * 100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 = (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861 : Int) * 100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH2)) = q11EdgeS000G017082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 1 4 q11EdgeS000G017082E2LogH2 q11EdgeS000G017082E2LogH1 q11EdgeS000G017082E2LogH2_exact hBridge32
theorem q11EdgeS000G017082E2LogH0_exact : hsum (q11EdgeS000G017082E2LogY ^ 2) 0 6 = q11EdgeS000G017082E2LogH0 := by
  have hBridge1 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt2 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge6 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge8 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082E2LogH0 = N3.frac (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116) (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082E2LogH1 = N3.frac (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861) (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055) := rfl
  have hInt19 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128362340046591733414201 : Int) * (33935303767083614239480709374817733494145654424152568605933413425508764149639846499931356181871692861 : Int) * (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) = (4356015001734772325882954939162224716254166569098847648317160267375970540002026356651146112709276401070987755925155167719061 : Int) * 6539784106806760104409401 * 100604251799465544800917582060509628852531247220972197291820055230863494542214764484898667846208868055 := rfl
  have hBridge23 : ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH1) = N3.frac (4356015001734772325882954939162224716254166569098847648317160267375970540002026356651146112709276401070987755925155167719061) (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 + (4356015001734772325882954939162224716254166569098847648317160267375970540002026356651146112709276401070987755925155167719061 : Int) * 1) * (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) = (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116 : Int) * 1 * 657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH1)) = N3.frac (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116) (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116 : Int) * 657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 = (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116 : Int) * 657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082E2LogY ^ 2) * q11EdgeS000G017082E2LogH1)) = q11EdgeS000G017082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 0 5 q11EdgeS000G017082E2LogH1 q11EdgeS000G017082E2LogH0 q11EdgeS000G017082E2LogH1_exact hBridge32
theorem q11EdgeS000G017082E2LogP0_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082E2LogP0 := by
  have hBridge1 : q11EdgeS000G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082E2LogP1_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082E2LogP1 := by
  have hBridge1 : q11EdgeS000G017082E2LogP1 = N3.frac (128362340046591733414201) (6539784106806760104409401) := rfl
  have hBridge2 : q11EdgeS000G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt4 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge8 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge10 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (128362340046591733414201 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 1 * 6539784106806760104409401 := rfl
  have hBridge15 : (q11EdgeS000G017082E2LogP0 * (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128362340046591733414201 : Int) * 6539784106806760104409401 = (128362340046591733414201 : Int) * 6539784106806760104409401 := rfl
  have hBridge19 : (q11EdgeS000G017082E2LogP0 * (q11EdgeS000G017082E2LogY ^ 2)) = q11EdgeS000G017082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 0 q11EdgeS000G017082E2LogP0 q11EdgeS000G017082E2LogP1 q11EdgeS000G017082E2LogP0_exact hBridge19
theorem q11EdgeS000G017082E2LogP2_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082E2LogP2 := by
  have hBridge1 : q11EdgeS000G017082E2LogP2 = N3.frac (16476890342236847853576848803219973972228468401) (42768776163642293052993864219627679602843017178801) := rfl
  have hBridge2 : q11EdgeS000G017082E2LogP1 = N3.frac (128362340046591733414201) (6539784106806760104409401) := rfl
  have hBridge3 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt4 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge8 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge10 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge9.trans hBridge8
  have hInt11 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42768776163642293052993864219627679602843017178801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128362340046591733414201 : Int) * (128362340046591733414201 : Int) * (42768776163642293052993864219627679602843017178801 : Int) = (16476890342236847853576848803219973972228468401 : Int) * 6539784106806760104409401 * 6539784106806760104409401 := rfl
  have hBridge15 : (q11EdgeS000G017082E2LogP1 * (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (16476890342236847853576848803219973972228468401) (42768776163642293052993864219627679602843017178801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42768776163642293052993864219627679602843017178801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42768776163642293052993864219627679602843017178801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16476890342236847853576848803219973972228468401 : Int) * 42768776163642293052993864219627679602843017178801 = (16476890342236847853576848803219973972228468401 : Int) * 42768776163642293052993864219627679602843017178801 := rfl
  have hBridge19 : (q11EdgeS000G017082E2LogP1 * (q11EdgeS000G017082E2LogY ^ 2)) = q11EdgeS000G017082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 1 q11EdgeS000G017082E2LogP1 q11EdgeS000G017082E2LogP2 q11EdgeS000G017082E2LogP1_exact hBridge19
theorem q11EdgeS000G017082E2LogP3_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082E2LogP3 := by
  have hBridge1 : q11EdgeS000G017082E2LogP3 = N3.frac (2115012201020609507029623976807835646034720137291952994009332773162601) (279698562622563665500605846031446318131710602802055842828832815431322308201) := rfl
  have hBridge2 : q11EdgeS000G017082E2LogP2 = N3.frac (16476890342236847853576848803219973972228468401) (42768776163642293052993864219627679602843017178801) := rfl
  have hBridge3 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt4 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge8 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge10 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge9.trans hBridge8
  have hInt11 : (42768776163642293052993864219627679602843017178801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (279698562622563665500605846031446318131710602802055842828832815431322308201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16476890342236847853576848803219973972228468401 : Int) * (128362340046591733414201 : Int) * (279698562622563665500605846031446318131710602802055842828832815431322308201 : Int) = (2115012201020609507029623976807835646034720137291952994009332773162601 : Int) * 42768776163642293052993864219627679602843017178801 * 6539784106806760104409401 := rfl
  have hBridge15 : (q11EdgeS000G017082E2LogP2 * (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (2115012201020609507029623976807835646034720137291952994009332773162601) (279698562622563665500605846031446318131710602802055842828832815431322308201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (279698562622563665500605846031446318131710602802055842828832815431322308201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (279698562622563665500605846031446318131710602802055842828832815431322308201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2115012201020609507029623976807835646034720137291952994009332773162601 : Int) * 279698562622563665500605846031446318131710602802055842828832815431322308201 = (2115012201020609507029623976807835646034720137291952994009332773162601 : Int) * 279698562622563665500605846031446318131710602802055842828832815431322308201 := rfl
  have hBridge19 : (q11EdgeS000G017082E2LogP2 * (q11EdgeS000G017082E2LogY ^ 2)) = q11EdgeS000G017082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 2 q11EdgeS000G017082E2LogP2 q11EdgeS000G017082E2LogP3 q11EdgeS000G017082E2LogP2_exact hBridge19
theorem q11EdgeS000G017082E2LogP4_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082E2LogP4 := by
  have hBridge1 : q11EdgeS000G017082E2LogP4 = N3.frac (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801) (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601) := rfl
  have hBridge2 : q11EdgeS000G017082E2LogP3 = N3.frac (2115012201020609507029623976807835646034720137291952994009332773162601) (279698562622563665500605846031446318131710602802055842828832815431322308201) := rfl
  have hBridge3 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt4 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge8 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge10 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge9.trans hBridge8
  have hInt11 : (279698562622563665500605846031446318131710602802055842828832815431322308201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2115012201020609507029623976807835646034720137291952994009332773162601 : Int) * (128362340046591733414201 : Int) * (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 : Int) = (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801 : Int) * 279698562622563665500605846031446318131710602802055842828832815431322308201 * 6539784106806760104409401 := rfl
  have hBridge15 : (q11EdgeS000G017082E2LogP3 * (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801) (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801 : Int) * 1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 = (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801 : Int) * 1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 := rfl
  have hBridge19 : (q11EdgeS000G017082E2LogP3 * (q11EdgeS000G017082E2LogY ^ 2)) = q11EdgeS000G017082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 3 q11EdgeS000G017082E2LogP3 q11EdgeS000G017082E2LogP4 q11EdgeS000G017082E2LogP3_exact hBridge19
theorem q11EdgeS000G017082E2LogP5_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082E2LogP5 := by
  have hBridge1 : q11EdgeS000G017082E2LogP5 = N3.frac (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001) (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001) := rfl
  have hBridge2 : q11EdgeS000G017082E2LogP4 = N3.frac (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801) (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601) := rfl
  have hBridge3 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt4 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge8 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge10 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge9.trans hBridge8
  have hInt11 : (1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (271487915350097909186303717306882855699434549613630871270701069133738318993341115354255496801 : Int) * (128362340046591733414201 : Int) * (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 : Int) = (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001 : Int) * 1829168214535737178198501492009265979136931767654039950760364640561154446222086626998157597203797601 * 6539784106806760104409401 := rfl
  have hBridge15 : (q11EdgeS000G017082E2LogP4 * (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001) (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001 : Int) * 11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 = (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001 : Int) * 11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 := rfl
  have hBridge19 : (q11EdgeS000G017082E2LogP4 * (q11EdgeS000G017082E2LogY ^ 2)) = q11EdgeS000G017082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 4 q11EdgeS000G017082E2LogP4 q11EdgeS000G017082E2LogP5 q11EdgeS000G017082E2LogP4_exact hBridge19
theorem q11EdgeS000G017082E2LogP6_exact : (q11EdgeS000G017082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082E2LogP6 := by
  have hBridge1 : q11EdgeS000G017082E2LogP6 = N3.frac (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201) (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401) := rfl
  have hBridge2 : q11EdgeS000G017082E2LogP5 = N3.frac (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001) (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001) := rfl
  have hBridge3 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hInt4 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge8 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge10 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge9.trans hBridge8
  have hInt11 : (11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34848824108709579429430370438802395600007706552505523032680995273825819020741040571752288017107430181582527163471001 : Int) * (128362340046591733414201 : Int) * (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 : Int) = (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201 : Int) * 11962365218096912106717058704258718587915429271332633780909771400411159034792717493002271751208356911968928286230542445647001 * 6539784106806760104409401 := rfl
  have hBridge15 : (q11EdgeS000G017082E2LogP5 * (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201) (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201 : Int) * 78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 = (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201 : Int) * 78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 := rfl
  have hBridge19 : (q11EdgeS000G017082E2LogP5 * (q11EdgeS000G017082E2LogY ^ 2)) = q11EdgeS000G017082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2LogY ^ 2) 5 q11EdgeS000G017082E2LogP5 q11EdgeS000G017082E2LogP6 q11EdgeS000G017082E2LogP5_exact hBridge19
def q11EdgeS000G017082E2LogPositive : QI := ⟨((-1976247977507 : Rat) / 1099511627776), ((-1976247977469 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082E2LogPositive_exact : logPos q11EdgeS000G017082E2LogArgument q11EdgeS000G017082E2LogK = q11EdgeS000G017082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082E2LogArgument q11EdgeS000G017082E2LogK q11EdgeS000G017082E2LogDown q11EdgeS000G017082E2LogUp q11EdgeS000G017082E2LogY q11EdgeS000G017082E2LogH0 q11EdgeS000G017082E2LogP6 q11EdgeS000G017082E2LogPositive
    q11EdgeS000G017082E2LogDown_exact q11EdgeS000G017082E2LogUp_exact q11EdgeS000G017082E2LogY_exact q11EdgeS000G017082E2LogH0_exact q11EdgeS000G017082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2LogDown = N3.frac (1457788531925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082E2LogUp = N3.frac (728894265963) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082E2LogY = N3.frac (358276904149) (2557300159701) := rfl
  have hBridge7 : q11EdgeS000G017082E2LogH0 = N3.frac (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116) (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055) := rfl
  have hBridge8 : q11EdgeS000G017082E2LogP6 = N3.frac (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201) (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1457788531925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457788531924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2557300159701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557300159700 rfl
  have hInt15 : (0 : Int) * 2557300159701 ≤ (358276904149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358276904149 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G017082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358276904149 : Int) * (662286101997064938195321183673391747051602776492393705598354587289989717453601488471776092429168906559362043498604989678304116 : Int) * (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) = (237281814284417272341133696763220998680134741310187610088232611162610099667319572840046251559035112907099692237138468502186898113004177284 : Int) * 2557300159701 * 657930086995330165869438228734229522335348609923294857950037427022613746913599462115124946316459630158291055742679834510585055 := rfl
  have hBridge21 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0) = N3.frac (237281814284417272341133696763220998680134741310187610088232611162610099667319572840046251559035112907099692237138468502186898113004177284) (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (237281814284417272341133696763220998680134741310187610088232611162610099667319572840046251559035112907099692237138468502186898113004177284 : Int) * (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) = (474563628568834544682267393526441997360269482620375220176465222325220199334639145680092503118070225814199384474276937004373796226008354568 : Int) * 1 * 1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) = N3.frac (474563628568834544682267393526441997360269482620375220176465222325220199334639145680092503118070225814199384474276937004373796226008354568) (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (200060880010403259793225174339929854560926919944527647279701382777277833569134606986707176764129044404392780423279128511020120269843519119413825091153683199096101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358276904149 : Int) * (4473276610466043118648924710561430967647956152791266720954308898795586233550683873559677678901079460787096358127049522209692565471585085201 : Int) * (200060880010403259793225174339929854560926919944527647279701382777277833569134606986707176764129044404392780423279128511020120269843519119413825091153683199096101 : Int) = (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * 2557300159701 * 78231285933128168375522448129128129625400027622303928350268533731295791712925888492054064323545504191863377577329944094885511427103765181838431856401 := rfl
  have hBridge31 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) = N3.frac (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949) (200060880010403259793225174339929854560926919944527647279701382777277833569134606986707176764129044404392780423279128511020120269843519119413825091153683199096101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2557300159701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (358276904149 : Int) * (358276904149 : Int) * (6539784106806760104409401 : Int) = (128362340046591733414201 : Int) * 2557300159701 * 2557300159701 := rfl
  have hBridge36 : (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) = N3.frac (128362340046591733414201) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G017082E2LogY ^ 2) = (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogY) := pow_two q11EdgeS000G017082E2LogY
  have hBridge38 : (q11EdgeS000G017082E2LogY ^ 2) = N3.frac (128362340046591733414201) (6539784106806760104409401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6539784106806760104409401 - (128362340046591733414201 : Int) * 1) * (6539784106806760104409401 : Int) = (6411421766760168370995200 : Int) * 1 * 6539784106806760104409401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2)) = N3.frac (6411421766760168370995200) (6539784106806760104409401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (200060880010403259793225174339929854560926919944527647279701382777277833569134606986707176764129044404392780423279128511020120269843519119413825091153683199096101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6539784106806760104409401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (196134101650367317371396503555726999174930781885432760960981758584571421616865931307002777496423369634710627780001181483181222037308671946407365329695009878835200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6411421766760168370995200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * 6539784106806760104409401 * (196134101650367317371396503555726999174930781885432760960981758584571421616865931307002777496423369634710627780001181483181222037308671946407365329695009878835200 : Int) = (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * 200060880010403259793225174339929854560926919944527647279701382777277833569134606986707176764129044404392780423279128511020120269843519119413825091153683199096101 * (6411421766760168370995200 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))) = N3.frac (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949) (196134101650367317371396503555726999174930781885432760960981758584571421616865931307002777496423369634710627780001181483181222037308671946407365329695009878835200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (196134101650367317371396503555726999174930781885432760960981758584571421616865931307002777496423369634710627780001181483181222037308671946407365329695009878835200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) = (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * 1 * 196134101650367317371396503555726999174930781885432760960981758584571421616865931307002777496423369634710627780001181483181222037308671946407365329695009878835200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2)))) = N3.frac (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949) (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G017082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G017082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G017082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G017082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((728894265963 : Int) * 1099511627776 - (1457788531925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G017082E2LogUp - q11EdgeS000G017082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1457788531925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1457788531925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1457788531925 : Int) = (1 : Int) * 1099511627776 * (1457788531925 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G017082E2LogUp - q11EdgeS000G017082E2LogDown) / q11EdgeS000G017082E2LogDown) = N3.frac (1) (1457788531925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32689016941727886228566083925954499862488463647572126826830293097428570269477655217833796249403894939118437963333530247196870339551445324401227554949168313139200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((474563628568834544682267393526441997360269482620375220176465222325220199334639145680092503118070225814199384474276937004373796226008354568 : Int) * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 - (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * 1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555) * (32689016941727886228566083925954499862488463647572126826830293097428570269477655217833796249403894939118437963333530247196870339551445324401227554949168313139200 : Int) = (9220083568917029099991942901211182509397672390252412882258839318591022926629021016626380488852115687138051432331034408615516118217780997982745884756242104036937 : Int) * 1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) = N3.frac (9220083568917029099991942901211182509397672390252412882258839318591022926629021016626380488852115687138051432331034408615516118217780997982745884756242104036937) (32689016941727886228566083925954499862488463647572126826830293097428570269477655217833796249403894939118437963333530247196870339551445324401227554949168313139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G017082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32689016941727886228566083925954499862488463647572126826830293097428570269477655217833796249403894939118437963333530247196870339551445324401227554949168313139200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (623493517717893337794610670584764477967995903922503029381376134823390393628647903782535481441572092802399405733748059219300658026722818840050269221289984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9220083568917029099991942901211182509397672390252412882258839318591022926629021016626380488852115687138051432331034408615516118217780997982745884756242104036937 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 32689016941727886228566083925954499862488463647572126826830293097428570269477655217833796249403894939118437963333530247196870339551445324401227554949168313139200) * (623493517717893337794610670584764477967995903922503029381376134823390393628647903782535481441572092802399405733748059219300658026722818840050269221289984000000000000000000000 : Int) = (-1120659183814771309244165470866880406526996089339458684413645116045812496039917384037457048885645778365529918627830873772335407692759325884628765993128878045302624272450854811 : Int) * 32689016941727886228566083925954499862488463647572126826830293097428570269477655217833796249403894939118437963333530247196870339551445324401227554949168313139200 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogK : Rat) * L2.hi)) = N3.frac (-1120659183814771309244165470866880406526996089339458684413645116045812496039917384037457048885645778365529918627830873772335407692759325884628765993128878045302624272450854811) (623493517717893337794610670584764477967995903922503029381376134823390393628647903782535481441572092802399405733748059219300658026722818840050269221289984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((474563628568834544682267393526441997360269482620375220176465222325220199334639145680092503118070225814199384474276937004373796226008354568 : Int) * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 + (1602671695399906140639481832907735370772287106529351465787640459142323990542102294100740675194976845625051125996711898832898269958220996553656675398949 : Int) * 1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555) * (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) = (27660250709956430690775640984912511194008487912301812859835220887348349698171711030963346054757828411804107988243205477839972152319139533864679647376039662908709 : Int) * 1682524716545250656419137201857199724553375946634350293595742821603857267920585900315756724462651263888717112759995033955631412326443868555 * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) = N3.frac (27660250709956430690775640984912511194008487912301812859835220887348349698171711030963346054757828411804107988243205477839972152319139533864679647376039662908709) (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1457788531925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27660250709956430690775640984912511194008487912301812859835220887348349698171711030963346054757828411804107988243205477839972152319139533864679647376039662908709 : Int) * 1457788531925 + (1 : Int) * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600) * (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) = (27660250710023701799497896313945287123031451096281769995169039774620627469003911914006681747483494308113022446791383917126195027948166177003913324794381576762661 : Int) * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 * 1457788531925 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogUp - q11EdgeS000G017082E2LogDown) / q11EdgeS000G017082E2LogDown)) = N3.frac (27660250710023701799497896313945287123031451096281769995169039774620627469003911914006681747483494308113022446791383917126195027948166177003913324794381576762661) (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G017082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1870480553153680013383832011754293433903987711767509088144128404470171180885943711347606444324716278407198217201244177657901974080168456520150807663869952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27660250710023701799497896313945287123031451096281769995169039774620627469003911914006681747483494308113022446791383917126195027948166177003913324794381576762661 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600) * (1870480553153680013383832011754293433903987711767509088144128404470171180885943711347606444324716278407198217201244177657901974080168456520150807663869952000000000000000000000 : Int) = (-3361977551381893759813027175029167324109500675686334849796360648894355292254916002858442057809730339253477338356428951240031113692504796591560867994690851043953430831372673327 : Int) * 98067050825183658685698251777863499587465390942716380480490879292285710808432965653501388748211684817355313890000590741590611018654335973203682664847504939417600 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogUp - q11EdgeS000G017082E2LogDown) / q11EdgeS000G017082E2LogDown)) + ((q11EdgeS000G017082E2LogK : Rat) * L2.lo)) = N3.frac (-3361977551381893759813027175029167324109500675686334849796360648894355292254916002858442057809730339253477338356428951240031113692504796591560867994690851043953430831372673327) (1870480553153680013383832011754293433903987711767509088144128404470171180885943711347606444324716278407198217201244177657901974080168456520150807663869952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (623493517717893337794610670584764477967995903922503029381376134823390393628647903782535481441572092802399405733748059219300658026722818840050269221289984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1976247977507 : Int) * 623493517717893337794610670584764477967995903922503029381376134823390393628647903782535481441572092802399405733748059219300658026722818840050269221289984000000000000000000000 ≤ (-1120659183814771309244165470866880406526996089339458684413645116045812496039917384037457048885645778365529918627830873772335407692759325884628765993128878045302624272450854811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408783501113848404084635004570481123692361153678762168038503935976921869666761571431784539648811818823153009380501054958817399522674604205856774613112403673032913794749169664 rfl
  have hInt114 : (-1120659183814771309244165470866880406526996089339458684413645116045812496039917384037457048885645778365529918627830873772335407692759325884628765993128878045302624272450854811 : Int) * 1099511627776 < ((-1976247977507 : Int)+1) * 623493517717893337794610670584764477967995903922503029381376134823390393628647903782535481441572092802399405733748059219300658026722818840050269221289984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214710016604044933709975666014283354275634750243740861342872198846468523961886332350750941792760273979246396353247004260483258504048214634193494608177580326967086205250830335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogK : Rat) * L2.hi))) = N3.frac (-1976247977507) 1099511627776 := root129_rdn_cert (-1976247977507 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1870480553153680013383832011754293433903987711767509088144128404470171180885943711347606444324716278407198217201244177657901974080168456520150807663869952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1976247977469 : Int)-1) * 1870480553153680013383832011754293433903987711767509088144128404470171180885943711347606444324716278407198217201244177657901974080168456520150807663869952000000000000000000000 < (-3361977551381893759813027175029167324109500675686334849796360648894355292254916002858442057809730339253477338356428951240031113692504796591560867994690851043953430831372673327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650270471842261401221040532149583957819257605684756003569701125244882461935627836503006529607332868743453411622994330521205003764801351683969675873995784257606981745532469247 rfl
  have hInt118 : (-3361977551381893759813027175029167324109500675686334849796360648894355292254916002858442057809730339253477338356428951240031113692504796591560867994690851043953430831372673327 : Int) * 1099511627776 ≤ (-1976247977469 : Int) * 1870480553153680013383832011754293433903987711767509088144128404470171180885943711347606444324716278407198217201244177657901974080168456520150807663869952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220210081311418612162791479604709476084730106082753084574427279225288718950315874844599914717383409663744805578249847136696970315367104836181131789874167742393018254467530752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogUp - q11EdgeS000G017082E2LogDown) / q11EdgeS000G017082E2LogDown)) + ((q11EdgeS000G017082E2LogK : Rat) * L2.lo))) = N3.frac (-1976247977469) 1099511627776 := root129_rup_cert (-1976247977469 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G017082E2LogPositive.lo = N3.frac (-1976247977507) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G017082E2LogPositive.hi = N3.frac (-1976247977469) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1976247977507 : Int) * 1099511627776 = (-1976247977507 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogK : Rat) * L2.hi))) = q11EdgeS000G017082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1976247977469 : Int) * 1099511627776 = (-1976247977469 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G017082E2LogY * q11EdgeS000G017082E2LogP6) / ((1 : Rat) - (q11EdgeS000G017082E2LogY ^ 2))))) + ((q11EdgeS000G017082E2LogUp - q11EdgeS000G017082E2LogDown) / q11EdgeS000G017082E2LogDown)) + ((q11EdgeS000G017082E2LogK : Rat) * L2.lo))) = q11EdgeS000G017082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G017082E2LogValue : QI := ⟨((-1976247977507 : Rat) / 1099511627776), ((-1976247977469 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082E2LogValue_exact : logI q11EdgeS000G017082E2LogArgument = q11EdgeS000G017082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082E2LogArgument q11EdgeS000G017082E2LogK q11EdgeS000G017082E2LogPositive q11EdgeS000G017082E2LogValue q11EdgeS000G017082E2LogK_exact q11EdgeS000G017082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2LogArgument = N3.frac (259048588762371990097578163133318718445121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (259048588762371990097578163133318718445121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259048588762371990097578163133318718445120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082E2LogPositive.lo = N3.frac (-1976247977507) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082E2LogPositive.hi = N3.frac (-1976247977469) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G017082E2LogValue.lo = N3.frac (-1976247977507) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082E2LogValue.hi = N3.frac (-1976247977469) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1976247977507 : Int) * 1099511627776 = (-1976247977507 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082E2LogPositive.lo = q11EdgeS000G017082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1976247977469 : Int) * 1099511627776 = (-1976247977469 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G017082E2LogPositive.hi = q11EdgeS000G017082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082E2AtanMagnitude : Rat := ((3996186767729075807 : Rat) / 302549075000000000)
def q11EdgeS000G017082E2AtanReduced : Rat := ((302549075000000000 : Rat) / 3996186767729075807)
def q11EdgeS000G017082E2AtanRatio : Rat := ((302549075000000000 : Rat) / 3996186767729075807)
def q11EdgeS000G017082E2AtanDown : Rat := ((83243413101 : Rat) / 1099511627776)
def q11EdgeS000G017082E2AtanUp : Rat := ((41621706551 : Rat) / 549755813888)
def q11EdgeS000G017082E2AtanIndex : Nat := 0
theorem q11EdgeS000G017082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082E2AtanArgument = q11EdgeS000G017082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082E2AtanArgument = N3.frac (3996186767729075807) (302549075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (302549075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302549074999999999 rfl
  have hInt5 : (0 : Int) * 302549075000000000 ≤ (3996186767729075807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3996186767729075807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082E2AtanMagnitude = N3.frac (3996186767729075807) (302549075000000000) := rfl
  have hInt8 : (302549075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (302549075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3996186767729075807 : Int) * 302549075000000000 = (3996186767729075807 : Int) * 302549075000000000 := rfl
  have hBridge11 : q11EdgeS000G017082E2AtanArgument = q11EdgeS000G017082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082E2AtanMagnitude = q11EdgeS000G017082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G017082E2AtanMagnitude = N3.frac (3996186767729075807) (302549075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (302549075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302549074999999999 rfl
  have hInt5 : (1 : Int) * 302549075000000000 < (3996186767729075807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3693637692729075806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (302549075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 302549075000000000 * (3996186767729075807 : Int) = (302549075000000000 : Int) * 1 * (3996186767729075807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082E2AtanMagnitude) = N3.frac (302549075000000000) (3996186767729075807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082E2AtanReduced = N3.frac (302549075000000000) (3996186767729075807) := rfl
  have hInt14 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (302549075000000000 : Int) * 3996186767729075807 = (302549075000000000 : Int) * 3996186767729075807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082E2AtanMagnitude) = q11EdgeS000G017082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082E2AtanIndex_exact : atIdx q11EdgeS000G017082E2AtanReduced = q11EdgeS000G017082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G017082E2AtanReduced = N3.frac (302549075000000000) (3996186767729075807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3996186767729075807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3996186767729075806 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (302549075000000000 : Int) * 8 < (1 : Int) * 3996186767729075807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575794167729075806 rfl
  have hBridge13 : q11EdgeS000G017082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082E2AtanIndex]
theorem q11EdgeS000G017082E2AtanRatio_exact : (q11EdgeS000G017082E2AtanReduced - (q11EdgeS000G017082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082E2AtanReduced * ((q11EdgeS000G017082E2AtanIndex : Rat) / 4)) = q11EdgeS000G017082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G017082E2AtanReduced = N3.frac (302549075000000000) (3996186767729075807) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((302549075000000000 : Int) * 1 - (0 : Int) * 3996186767729075807) * (3996186767729075807 : Int) = (302549075000000000 : Int) * 3996186767729075807 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082E2AtanReduced - ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (302549075000000000) (3996186767729075807) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (302549075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3996186767729075807 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082E2AtanReduced * ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082E2AtanReduced * ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (302549075000000000 : Int) * 1 * (3996186767729075807 : Int) = (302549075000000000 : Int) * 3996186767729075807 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082E2AtanReduced - ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082E2AtanReduced * ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (302549075000000000) (3996186767729075807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082E2AtanRatio = N3.frac (302549075000000000) (3996186767729075807) := rfl
  have hInt35 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3996186767729075807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (302549075000000000 : Int) * 3996186767729075807 = (302549075000000000 : Int) * 3996186767729075807 := rfl
  have hBridge38 : ((q11EdgeS000G017082E2AtanReduced - ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082E2AtanReduced * ((q11EdgeS000G017082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082E2AtanDown_exact : rdn q11EdgeS000G017082E2AtanRatio = q11EdgeS000G017082E2AtanDown := by
  have hBridge1 : q11EdgeS000G017082E2AtanRatio = N3.frac (302549075000000000) (3996186767729075807) := rfl
  have hInt2 : 0 < (3996186767729075807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83243413101 : Int) * 3996186767729075807 ≤ (302549075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551714148954052493 rfl
  have hInt4 : (302549075000000000 : Int) * 1099511627776 < ((83243413101 : Int)+1) * 3996186767729075807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3444472618775023313 rfl
  have hBridge5 : (rdn q11EdgeS000G017082E2AtanRatio) = N3.frac (83243413101) 1099511627776 := root129_rdn_cert (83243413101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83243413101 : Int) * 1099511627776 = (83243413101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082E2AtanRatio) = q11EdgeS000G017082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082E2AtanUp_exact : rup q11EdgeS000G017082E2AtanRatio = q11EdgeS000G017082E2AtanUp := by
  have hBridge1 : q11EdgeS000G017082E2AtanRatio = N3.frac (302549075000000000) (3996186767729075807) := rfl
  have hInt2 : 0 < (3996186767729075807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83243413102 : Int)-1) * 3996186767729075807 < (302549075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551714148954052492 rfl
  have hInt4 : (302549075000000000 : Int) * 1099511627776 ≤ (83243413102 : Int) * 3996186767729075807 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3444472618775023314 rfl
  have hBridge5 : (rup q11EdgeS000G017082E2AtanRatio) = N3.frac (83243413102) 1099511627776 := root129_rup_cert (83243413102 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082E2AtanUp = N3.frac (41621706551) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83243413102 : Int) * 549755813888 = (41621706551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082E2AtanRatio) = q11EdgeS000G017082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082E2AtanH0 : Rat := ((992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G017082E2AtanH1 : Rat := ((819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G017082E2AtanH2 : Rat := ((135492687164037938551846970653753523229912862792044073327368156056851986677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G017082E2AtanH3 : Rat := ((16005182446263480286924671230978905949374995364215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G017082E2AtanH4 : Rat := ((13235818823338587275842127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082E2AtanP1 : Rat := ((6929465824703738436201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082E2AtanP2 : Rat := ((48017496615737061861875315575834628947312401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082E2AtanP3 : Rat := ((332735601786577388720684417553635473610703618981648139901554628601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082E2AtanP4 : Rat := ((2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082E2AtanP5 : Rat := ((15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082E2AtanP6 : Rat := ((110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082E2AtanH6_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 6 0 = q11EdgeS000G017082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082E2AtanH5_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 5 1 = q11EdgeS000G017082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6929465824703738436201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH6)) = q11EdgeS000G017082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E2AtanDown ^ 2) 5 0 q11EdgeS000G017082E2AtanH6 q11EdgeS000G017082E2AtanH5 q11EdgeS000G017082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_305f7d5f18423a03 : q11EdgeS000G017082E2AtanH4 = N3.frac (13235818823338587275842127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanH4_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 4 2 = q11EdgeS000G017082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH4 = N3.frac (13235818823338587275842127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_305f7d5f18423a03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6929465824703738436201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6929465824703738436201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH5) = N3.frac (-6929465824703738436201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6929465824703738436201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13235818823338587275842127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH5)) = N3.frac (13235818823338587275842127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13235818823338587275842127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13235818823338587275842127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH5)) = q11EdgeS000G017082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E2AtanDown ^ 2) 4 1 q11EdgeS000G017082E2AtanH5 q11EdgeS000G017082E2AtanH4 q11EdgeS000G017082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_572be9bc493b8a4b : q11EdgeS000G017082E2AtanH3 = N3.frac (16005182446263480286924671230978905949374995364215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanH3_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 3 3 = q11EdgeS000G017082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH3 = N3.frac (16005182446263480286924671230978905949374995364215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_572be9bc493b8a4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E2AtanH4 = N3.frac (13235818823338587275842127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_305f7d5f18423a03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6929465824703738436201 : Int) * (13235818823338587275842127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10190794910921687616551704128601038120037515503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH4) = N3.frac (-10190794910921687616551704128601038120037515503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10190794910921687616551704128601038120037515503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16005182446263480286924671230978905949374995364215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH4)) = N3.frac (16005182446263480286924671230978905949374995364215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16005182446263480286924671230978905949374995364215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16005182446263480286924671230978905949374995364215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH4)) = q11EdgeS000G017082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E2AtanDown ^ 2) 3 2 q11EdgeS000G017082E2AtanH4 q11EdgeS000G017082E2AtanH3 q11EdgeS000G017082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_190ca683f06e2d5b : q11EdgeS000G017082E2AtanH2 = N3.frac (135492687164037938551846970653753523229912862792044073327368156056851986677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanH2_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 2 4 = q11EdgeS000G017082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH2 = N3.frac (135492687164037938551846970653753523229912862792044073327368156056851986677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_190ca683f06e2d5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E2AtanH3 = N3.frac (16005182446263480286924671230978905949374995364215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_572be9bc493b8a4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6929465824703738436201 : Int) * (16005182446263480286924671230978905949374995364215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-110907364779530965213387380690240497760679453475717289599104288535947215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH3) = N3.frac (-110907364779530965213387380690240497760679453475717289599104288535947215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-110907364779530965213387380690240497760679453475717289599104288535947215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135492687164037938551846970653753523229912862792044073327368156056851986677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH3)) = N3.frac (135492687164037938551846970653753523229912862792044073327368156056851986677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135492687164037938551846970653753523229912862792044073327368156056851986677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135492687164037938551846970653753523229912862792044073327368156056851986677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH3)) = q11EdgeS000G017082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E2AtanDown ^ 2) 2 3 q11EdgeS000G017082E2AtanH3 q11EdgeS000G017082E2AtanH2 q11EdgeS000G017082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_132f8ab6c655e19e : q11EdgeS000G017082E2AtanH1 = N3.frac (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanH1_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 1 5 = q11EdgeS000G017082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH1 = N3.frac (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_132f8ab6c655e19e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E2AtanH2 = N3.frac (135492687164037938551846970653753523229912862792044073327368156056851986677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_190ca683f06e2d5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6929465824703738436201 : Int) * (135492687164037938551846970653753523229912862792044073327368156056851986677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-938891945200475788815926999664228494229402920284183629870515776089526683583228770402992066494077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH2) = N3.frac (-938891945200475788815926999664228494229402920284183629870515776089526683583228770402992066494077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-938891945200475788815926999664228494229402920284183629870515776089526683583228770402992066494077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH2)) = N3.frac (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH2)) = q11EdgeS000G017082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E2AtanDown ^ 2) 1 4 q11EdgeS000G017082E2AtanH2 q11EdgeS000G017082E2AtanH1 q11EdgeS000G017082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a89bcd6cf534a31 : q11EdgeS000G017082E2AtanH0 = N3.frac (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanH0_exact : hsum (-q11EdgeS000G017082E2AtanDown ^ 2) 0 6 = q11EdgeS000G017082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge8 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (-6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082E2AtanH0 = N3.frac (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a89bcd6cf534a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082E2AtanH1 = N3.frac (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_132f8ab6c655e19e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6929465824703738436201 : Int) * (819538332993948954355635575876284878639353032346458765539999471683286014374796925447631427271099529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1892987623505413834291949568122376342132667753283597971625506501769544774714696634244923824014961563885060714473429216443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH1) = N3.frac (-1892987623505413834291949568122376342132667753283597971625506501769544774714696634244923824014961563885060714473429216443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1892987623505413834291949568122376342132667753283597971625506501769544774714696634244923824014961563885060714473429216443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH1)) = N3.frac (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082E2AtanDown ^ 2)) * q11EdgeS000G017082E2AtanH1)) = q11EdgeS000G017082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082E2AtanDown ^ 2) 0 5 q11EdgeS000G017082E2AtanH1 q11EdgeS000G017082E2AtanH0 q11EdgeS000G017082E2AtanH1_exact hBridge33
theorem q11EdgeS000G017082E2AtanP0_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33bd6f0c51542479 : q11EdgeS000G017082E2AtanP1 = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanP1_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP1 = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33bd6f0c51542479
  have hBridge2 : q11EdgeS000G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge10 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6929465824703738436201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E2AtanP0 * (q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6929465824703738436201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6929465824703738436201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E2AtanP0 * (q11EdgeS000G017082E2AtanDown ^ 2)) = q11EdgeS000G017082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2AtanDown ^ 2) 0 q11EdgeS000G017082E2AtanP0 q11EdgeS000G017082E2AtanP1 q11EdgeS000G017082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fde83bea795d6ade : q11EdgeS000G017082E2AtanP2 = N3.frac (48017496615737061861875315575834628947312401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanP2_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP2 = N3.frac (48017496615737061861875315575834628947312401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fde83bea795d6ade
  have hBridge2 : q11EdgeS000G017082E2AtanP1 = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33bd6f0c51542479
  have hBridge3 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge10 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6929465824703738436201 : Int) * (6929465824703738436201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (48017496615737061861875315575834628947312401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E2AtanP1 * (q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (48017496615737061861875315575834628947312401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48017496615737061861875315575834628947312401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (48017496615737061861875315575834628947312401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E2AtanP1 * (q11EdgeS000G017082E2AtanDown ^ 2)) = q11EdgeS000G017082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2AtanDown ^ 2) 1 q11EdgeS000G017082E2AtanP1 q11EdgeS000G017082E2AtanP2 q11EdgeS000G017082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9801c2cf9377d42 : q11EdgeS000G017082E2AtanP3 = N3.frac (332735601786577388720684417553635473610703618981648139901554628601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanP3_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP3 = N3.frac (332735601786577388720684417553635473610703618981648139901554628601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9801c2cf9377d42
  have hBridge2 : q11EdgeS000G017082E2AtanP2 = N3.frac (48017496615737061861875315575834628947312401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fde83bea795d6ade
  have hBridge3 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge10 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48017496615737061861875315575834628947312401 : Int) * (6929465824703738436201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (332735601786577388720684417553635473610703618981648139901554628601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E2AtanP2 * (q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (332735601786577388720684417553635473610703618981648139901554628601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332735601786577388720684417553635473610703618981648139901554628601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (332735601786577388720684417553635473610703618981648139901554628601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E2AtanP2 * (q11EdgeS000G017082E2AtanDown ^ 2)) = q11EdgeS000G017082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2AtanDown ^ 2) 2 q11EdgeS000G017082E2AtanP2 q11EdgeS000G017082E2AtanP3 q11EdgeS000G017082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e87e52c488ab7993 : q11EdgeS000G017082E2AtanP4 = N3.frac (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanP4_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP4 = N3.frac (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e87e52c488ab7993
  have hBridge2 : q11EdgeS000G017082E2AtanP3 = N3.frac (332735601786577388720684417553635473610703618981648139901554628601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9801c2cf9377d42
  have hBridge3 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge10 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332735601786577388720684417553635473610703618981648139901554628601 : Int) * (6929465824703738436201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E2AtanP3 * (q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E2AtanP3 * (q11EdgeS000G017082E2AtanDown ^ 2)) = q11EdgeS000G017082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2AtanDown ^ 2) 3 q11EdgeS000G017082E2AtanP3 q11EdgeS000G017082E2AtanP4 q11EdgeS000G017082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3914df30b130d3a9 : q11EdgeS000G017082E2AtanP5 = N3.frac (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanP5_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP5 = N3.frac (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3914df30b130d3a9
  have hBridge2 : q11EdgeS000G017082E2AtanP4 = N3.frac (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e87e52c488ab7993
  have hBridge3 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge10 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2305679981242320189140830386617623249331048550567645036518429925451582956644441088384801 : Int) * (6929465824703738436201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E2AtanP4 * (q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E2AtanP4 * (q11EdgeS000G017082E2AtanDown ^ 2)) = q11EdgeS000G017082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2AtanDown ^ 2) 4 q11EdgeS000G017082E2AtanP4 q11EdgeS000G017082E2AtanP5 q11EdgeS000G017082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_56ed104ac105e508 : q11EdgeS000G017082E2AtanP6 = N3.frac (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanP6_exact : (q11EdgeS000G017082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G017082E2AtanP6 = N3.frac (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_56ed104ac105e508
  have hBridge2 : q11EdgeS000G017082E2AtanP5 = N3.frac (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3914df30b130d3a9
  have hBridge3 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83243413101 : Int) * (83243413101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6929465824703738436201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082E2AtanDown ^ 2) = (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanDown) := pow_two q11EdgeS000G017082E2AtanDown
  have hBridge10 : (q11EdgeS000G017082E2AtanDown ^ 2) = N3.frac (6929465824703738436201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15977130632722214437496021510194425780384200216474844507049774303422351278021626240192824844460614280676581001 : Int) * (6929465824703738436201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082E2AtanP5 * (q11EdgeS000G017082E2AtanDown ^ 2)) = N3.frac (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082E2AtanP5 * (q11EdgeS000G017082E2AtanDown ^ 2)) = q11EdgeS000G017082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082E2AtanDown ^ 2) 5 q11EdgeS000G017082E2AtanP5 q11EdgeS000G017082E2AtanP6 q11EdgeS000G017082E2AtanP5_exact hBridge19
def q11EdgeS000G017082E2AtanSeries : QI := ⟨((1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Rat) / (5005 * 2 ^ 520)), ((1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G017082E2AtanShifted : QI := ⟨((1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Rat) / (5005 * 2 ^ 520)), ((1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G017082E2AtanPositive : QI := ⟨((489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G017082E2AtanValue : QI := ⟨((205502989563 : Rat) / 137438953472), ((822011958253 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_963df0700e732975 : q11EdgeS000G017082E2AtanSeries.lo = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75384f5b0b541cf0 : q11EdgeS000G017082E2AtanSeries.hi = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanSeries_exact : atser q11EdgeS000G017082E2AtanRatio = q11EdgeS000G017082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082E2AtanRatio q11EdgeS000G017082E2AtanDown q11EdgeS000G017082E2AtanUp q11EdgeS000G017082E2AtanH0 q11EdgeS000G017082E2AtanP6 q11EdgeS000G017082E2AtanSeries
    q11EdgeS000G017082E2AtanDown_exact q11EdgeS000G017082E2AtanUp_exact q11EdgeS000G017082E2AtanH0_exact q11EdgeS000G017082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2AtanDown = N3.frac (83243413101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082E2AtanUp = N3.frac (41621706551) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082E2AtanH0 = N3.frac (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a89bcd6cf534a31
  have hBridge7 : q11EdgeS000G017082E2AtanP6 = N3.frac (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_56ed104ac105e508
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (83243413101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83243413101 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (83243413101 : Int) * (992273215439954393183236931653037195274804062485967454468178345766379789701769163298168537188838103538937660495034355733317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (82600209181925695012351970289953478047578919790352405827935978295573567271401876050972571177931331499101197711274633033495894819986017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanH0) = N3.frac (82600209181925695012351970289953478047578919790352405827935978295573567271401876050972571177931331499101197711274633033495894819986017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (83243413101 : Int) * (110712980696275801956679090058738376076220128567790572888625630852724432307134020935143227961040148140736125394816395429887047217201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) = N3.frac (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) / (13 : Rat)) = N3.frac (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((82600209181925695012351970289953478047578919790352405827935978295573567271401876050972571177931331499101197711274633033495894819986017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanH0) - ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) / (13 : Rat))) = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((82600209181925695012351970289953478047578919790352405827935978295573567271401876050972571177931331499101197711274633033495894819986017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9216126387743125194509901599848340994594687624979922141821314253210070809858467814075310053763478985325534372474837928817855953270555315950301 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1298147832612794958328611334153747494948679258951968864934475367719593787788596643479453981590940883597375791148270925869207803417006514582681465592355886898781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanH0) + ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) / (13 : Rat))) = N3.frac (1298147832612794958328611334153747494948679258951968864934475367719593787788596643479453981590940883597375791148270925869207803417006514582681465592355886898781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41621706551 : Int) * 1099511627776 - (83243413101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082E2AtanUp - q11EdgeS000G017082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1298147832612794958328611334153747494948679258951968864934475367719593787788596643479453981590940883597375791148270925869207803417006514582681465592355886898781 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanH0) + ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G017082E2AtanUp - q11EdgeS000G017082E2AtanDown)) = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082E2AtanSeries.lo = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_963df0700e732975
  have hBridge52 : q11EdgeS000G017082E2AtanSeries.hi = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75384f5b0b541cf0
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanH0) - ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) / (13 : Rat))) = q11EdgeS000G017082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanH0) + ((q11EdgeS000G017082E2AtanDown * q11EdgeS000G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G017082E2AtanUp - q11EdgeS000G017082E2AtanDown)) = q11EdgeS000G017082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03b7b058f2762f0d : q11EdgeS000G017082E2AtanShifted.lo = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a54fa78b3a768197 : q11EdgeS000G017082E2AtanShifted.hi = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanShifted_exact : atanS q11EdgeS000G017082E2AtanReduced = q11EdgeS000G017082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082E2AtanReduced q11EdgeS000G017082E2AtanRatio q11EdgeS000G017082E2AtanIndex q11EdgeS000G017082E2AtanSeries q11EdgeS000G017082E2AtanShifted
    q11EdgeS000G017082E2AtanIndex_exact q11EdgeS000G017082E2AtanRatio_exact q11EdgeS000G017082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2AtanSeries.lo = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_963df0700e732975
  have hBridge5 : q11EdgeS000G017082E2AtanSeries.hi = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75384f5b0b541cf0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082E2AtanSeries.lo) = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082E2AtanSeries.hi) = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082E2AtanShifted.lo = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b7b058f2762f0d
  have hBridge17 : q11EdgeS000G017082E2AtanShifted.hi = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a54fa78b3a768197
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082E2AtanSeries.lo) = q11EdgeS000G017082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082E2AtanSeries.hi) = q11EdgeS000G017082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3b81823198666b70 : q11EdgeS000G017082E2AtanPositive.lo = N3.frac (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c6b8d74f461e108 : q11EdgeS000G017082E2AtanPositive.hi = N3.frac (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082E2AtanPositive_exact : atanP q11EdgeS000G017082E2AtanMagnitude = q11EdgeS000G017082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082E2AtanMagnitude q11EdgeS000G017082E2AtanReduced q11EdgeS000G017082E2AtanShifted q11EdgeS000G017082E2AtanPositive
    q11EdgeS000G017082E2AtanReduced_exact q11EdgeS000G017082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2AtanMagnitude = N3.frac (3996186767729075807) (302549075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (302549075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302549074999999999 rfl
  have hInt7 : (1 : Int) * 302549075000000000 < (3996186767729075807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3693637692729075806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082E2AtanShifted.lo = N3.frac (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b7b058f2762f0d
  have hBridge24 : q11EdgeS000G017082E2AtanShifted.hi = N3.frac (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a54fa78b3a768197
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1298147832628419309822942875271812389083794056312240598638513548329643868371521629032246908519643015643208568463925859659470443564598231700956303460313869229661 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082E2AtanShifted.hi) = N3.frac (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1298147832612787861911292771947347722324447375729403027025004133179544585376621671724930390570724045608634393269452225207740997791801324833597447264762605167011 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082E2AtanShifted.lo) = N3.frac (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082E2AtanPositive.lo = N3.frac (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b81823198666b70
  have hBridge46 : q11EdgeS000G017082E2AtanPositive.hi = N3.frac (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c6b8d74f461e108
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082E2AtanShifted.hi) = q11EdgeS000G017082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082E2AtanShifted.lo) = q11EdgeS000G017082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082E2AtanValue_exact : atanI q11EdgeS000G017082E2AtanArgument = q11EdgeS000G017082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082E2AtanArgument q11EdgeS000G017082E2AtanMagnitude q11EdgeS000G017082E2AtanPositive q11EdgeS000G017082E2AtanValue
    q11EdgeS000G017082E2AtanMagnitude_exact q11EdgeS000G017082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2AtanArgument = N3.frac (3996186767729075807) (302549075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (302549075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302549074999999999 rfl
  have hInt7 : (0 : Int) * 302549075000000000 ≤ (3996186767729075807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3996186767729075807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082E2AtanPositive.lo = N3.frac (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b81823198666b70
  have hBridge10 : q11EdgeS000G017082E2AtanPositive.hi = N3.frac (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c6b8d74f461e108
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644023916504 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120189739893542814232984701309587585793381464336088119403841652628741450501403128701919897642220175594440012026547176298326994421870510503370310242759243768901416527748661248 rfl
  have hInt13 : (489936972361598897510161653395503508296496545825968154983289020272920115227847804047408620464487676946716434221903303625970991147820486135328898359764219101026406673708062423 : Int) * 1099511627776 < ((1644023916504 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207476659956860986955335587342855089343504404472822666023435813317681542518704794241895438599602830536363745054621586809695652958372617341267875368937293831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G017082E2AtanPositive.lo) = N3.frac (1644023916504) 1099511627776 := root129_rdn_cert (1644023916504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644023916506 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120338564352632471250837492571458627910552521662749030153261721889065341424609475555081463135614066754041868525339852421091901755913572269479287541687443647319828135344603135 rfl
  have hInt17 : (489936972361897043719831641723423447734707180330884222187661297043381052573923781016943983223718903703513417992240410036395850497435255329045869663139419726796114020223576361 : Int) * 1099511627776 ≤ (1644023916506 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207327835497771329937482796080984047226333347146161755274015744057357651595498447388733873106208939376761888555828910686930745624329555575158898070009093952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G017082E2AtanPositive.hi) = N3.frac (1644023916506) 1099511627776 := root129_rup_cert (1644023916506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082E2AtanValue.lo = N3.frac (205502989563) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G017082E2AtanValue.hi = N3.frac (822011958253) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644023916504 : Int) * 137438953472 = (205502989563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082E2AtanPositive.lo) = q11EdgeS000G017082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644023916506 : Int) * 549755813888 = (822011958253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082E2AtanPositive.hi) = q11EdgeS000G017082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082E2 : EV := ⟨⟨((-398463547285 : Rat) / 549755813888), ((-796927094561 : Rat) / 1099511627776)⟩, ⟨((-1976247977507 : Rat) / 2199023255552), ((-1976247977469 : Rat) / 2199023255552)⟩, ⟨((205502989563 : Rat) / 137438953472), ((822011958253 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G017082E2AtU_exact : edge q11EdgeS000G017082E2U q11EdgeS000G017082Y = q11EdgeS000G017082E2 := by
  refine q11Edge082_exact q11EdgeS000G017082E2U q11EdgeS000G017082Y q11EdgeS000G017082E2LogArgument q11EdgeS000G017082E2AtanArgument q11EdgeS000G017082E2LogValue q11EdgeS000G017082E2AtanValue q11EdgeS000G017082E2
    q11EdgeS000G017082E2LogArgument_exact q11EdgeS000G017082E2AtanArgument_exact q11EdgeS000G017082E2LogValue_exact q11EdgeS000G017082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082E2U = N3.frac (507515719501592627489) (1250225225792208805000) := rfl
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
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (507515719501592627489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507515719501592627489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082E2LogValue.lo = N3.frac (-1976247977507) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082E2LogValue.hi = N3.frac (-1976247977469) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1976247977507 : Int) * (2199023255552 : Int) = (-1976247977507 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) = N3.frac (-1976247977507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1976247977469 : Int) * (2199023255552 : Int) = (-1976247977469 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) = N3.frac (-1976247977469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082E2AtanValue.lo = N3.frac (205502989563) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G017082E2AtanValue.hi = N3.frac (822011958253) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1976247977507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4175271233059 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4175271233059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507515719501592627489 : Int) * (-4175271233059 : Int) * (2749274346194817284648059535360000 : Int) = (-2119015783960240222690300688958851 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2119015783960240222690300688958851) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536967645741175250907824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (205502989563 : Int) * (536967645741175250907824128 : Int) = (24675599700176808239296875 : Int) * 250045045158441761 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.lo) = N3.frac (24675599700176808239296875) (536967645741175250907824128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536967645741175250907824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2119015783960240222690300688958851 : Int) * 536967645741175250907824128 + (24675599700176808239296875 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-1992676713495334964505100688958851 : Int) * 2749274346194817284648059535360000 * 536967645741175250907824128 := rfl
  have hBridge57 : ((q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.lo)) = N3.frac (-1992676713495334964505100688958851) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1976247977469 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4175271233021 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4175271233021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507515719501592627489 : Int) * (-4175271233021 : Int) * (2749274346194817284648059535360000 : Int) = (-2119015783940954625349240169114269 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2119015783940954625349240169114269) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (822011958253 : Int) * (2147870582964701003631296512 : Int) = (98702398800827307121328125 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.hi) = N3.frac (98702398800827307121328125) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2119015783940954625349240169114269 : Int) * 2147870582964701003631296512 + (98702398800827307121328125 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-1992676713475895672233940169114269 : Int) * 2749274346194817284648059535360000 * 2147870582964701003631296512 := rfl
  have hBridge77 : ((q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.hi)) = N3.frac (-1992676713475895672233940169114269) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-796927094570 : Int) * 2749274346194817284648059535360000 ≤ (-1992676713495334964505100688958851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2286340441224309730903645302554624 rfl
  have hInt80 : (-1992676713495334964505100688958851 : Int) * 1099511627776 < ((-796927094570 : Int)+1) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462933904970507553744414232805375 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.lo))) = N3.frac (-796927094570) 1099511627776 := root129_rdn_cert (-796927094570 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-796927094561 : Int)-1) * 2749274346194817284648059535360000 < (-1992676713475895672233940169114269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1665873559542890608621874373984255 rfl
  have hInt84 : (-1992676713475895672233940169114269 : Int) * 1099511627776 ≤ (-796927094561 : Int) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1083400786651926676026185161375744 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.hi))) = N3.frac (-796927094561) 1099511627776 := root129_rup_cert (-796927094561 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082E2.g.lo = N3.frac (-398463547285) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-796927094570 : Int) * 549755813888 = (-398463547285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.lo))) = q11EdgeS000G017082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082E2.g.hi = N3.frac (-796927094561) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-796927094561 : Int) * 1099511627776 = (-796927094561 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082E2AtanValue.hi))) = q11EdgeS000G017082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082E2.l.lo = N3.frac (-1976247977507) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1976247977507 : Int) * 2199023255552 = (-1976247977507 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.lo) = q11EdgeS000G017082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082E2.l.hi = N3.frac (-1976247977469) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1976247977469 : Int) * 2199023255552 = (-1976247977469 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082E2LogValue.hi) = q11EdgeS000G017082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082E2.a.lo = N3.frac (205502989563) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205502989563 : Int) * 137438953472 = (205502989563 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G017082E2AtanValue.lo = q11EdgeS000G017082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082E2.a.hi = N3.frac (822011958253) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (822011958253 : Int) * 549755813888 = (822011958253 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G017082E2AtanValue.hi = q11EdgeS000G017082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082E2_exact : edge (q11EdgeS000G017082X - 2) q11EdgeS000G017082Y = q11EdgeS000G017082E2 := by
  rw [q11EdgeS000G017082E2U_exact]
  exact q11EdgeS000G017082E2AtU_exact

end Li2Lean.P0.Q11Data
end
