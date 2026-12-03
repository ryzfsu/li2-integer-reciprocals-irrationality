/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082E2U : Rat := ((123228282039351227489 : Rat) / 314254124249208805000)
def q11EdgeS002G017082E2LogArgument : Rat := ((18059835424143609286576056900891029245121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082E2AtanArgument : Rat := ((123228282039351227489 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082E2U_exact : q11EdgeS002G017082X - 2 = q11EdgeS002G017082E2U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 1 - (2 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (123228282039351227489 : Int) * 314254124249208805000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082X - (2 : Rat)) = N3.frac (123228282039351227489) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082E2U = N3.frac (123228282039351227489) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (123228282039351227489 : Int) * 314254124249208805000 = (123228282039351227489 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X - (2 : Rat)) = q11EdgeS002G017082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082E2LogArgument_exact : q11EdgeS002G017082E2U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082E2LogArgument := by
  have hBridge1 : q11EdgeS002G017082E2U = N3.frac (123228282039351227489) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123228282039351227489 : Int) * (123228282039351227489 : Int) * (98755654607637165478828668489528025000000 : Int) = (15185209494369892317669806900891029245121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082E2U * q11EdgeS002G017082E2U) = N3.frac (15185209494369892317669806900891029245121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2U ^ 2) = (q11EdgeS002G017082E2U * q11EdgeS002G017082E2U) := pow_two q11EdgeS002G017082E2U
  have hBridge8 : (q11EdgeS002G017082E2U ^ 2) = N3.frac (15185209494369892317669806900891029245121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15185209494369892317669806900891029245121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (18059835424143609286576056900891029245121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082E2U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (18059835424143609286576056900891029245121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082E2LogArgument = N3.frac (18059835424143609286576056900891029245121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18059835424143609286576056900891029245121 : Int) * 98755654607637165478828668489528025000000 = (18059835424143609286576056900891029245121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082E2U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082E2AtanArgument_exact : q11EdgeS002G017082E2U / q11EdgeS002G017082Y = q11EdgeS002G017082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G017082E2U = N3.frac (123228282039351227489) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123228282039351227489 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (123228282039351227489 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082E2U / q11EdgeS002G017082Y) = N3.frac (123228282039351227489) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082E2AtanArgument = N3.frac (123228282039351227489) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123228282039351227489 : Int) * 53615538137500000000 = (123228282039351227489 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082E2U / q11EdgeS002G017082Y) = q11EdgeS002G017082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082E2LogK : Int := -2
def q11EdgeS002G017082E2LogDown : Rat := ((402144041745 : Rat) / 549755813888)
def q11EdgeS002G017082E2LogUp : Rat := ((804288083491 : Rat) / 1099511627776)
def q11EdgeS002G017082E2LogY : Rat := ((-147611772143 : Rat) / 951899855633)
theorem q11EdgeS002G017082E2LogK_exact : logRed q11EdgeS002G017082E2LogArgument = q11EdgeS002G017082E2LogK := by
  have hBridge1 : q11EdgeS002G017082E2LogArgument = N3.frac (18059835424143609286576056900891029245121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41064895488472065672174093494641847001281 : Int) * 18059835424143609286576056900891029245121 + (-7509699137512578247806008541978109707318 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082E2LogArgument.num = (18059835424143609286576056900891029245121 : Int) ∧ q11EdgeS002G017082E2LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (41064895488472065672174093494641847001281) (-7509699137512578247806008541978109707318) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18059835424143609286576056900891029245121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18059835424143609286576056900891029245121 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18059835424143609286576056900891029245121 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12344456825954645684853583561191003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18059835424143609286576056900891029245121 : Int) * 8 * (12344456825954645684853583561191003125000 : Int) = (18059835424143609286576056900891029245121 : Int) * 98755654607637165478828668489528025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G017082E2LogArgument / pow2z (-3 : Int)) = N3.frac (18059835424143609286576056900891029245121) (12344456825954645684853583561191003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12344456825954645684853583561191003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12344456825954645684853583561191003124999 rfl
  have hInt42 : (4 : Int) * 12344456825954645684853583561191003125000 < (18059835424143609286576056900891029245121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4801678968612245120313836457909075235362 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G017082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18059835424143609286576056900891029245121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G017082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G017082E2LogDown_exact : rdn (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK) = q11EdgeS002G017082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G017082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G017082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G017082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G017082E2LogArgument = N3.frac (18059835424143609286576056900891029245121) (98755654607637165478828668489528025000000) := rfl
  have hInt11 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18059835424143609286576056900891029245121 : Int) * 4 * (24688913651909291369707167122382006250000 : Int) = (18059835424143609286576056900891029245121 : Int) * 98755654607637165478828668489528025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK) = N3.frac (18059835424143609286576056900891029245121) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24688913651909291369707167122382006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (804288083490 : Int) * 24688913651909291369707167122382006250000 ≤ (18059835424143609286576056900891029245121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22586282405215901348531379625309403580896 rfl
  have hInt19 : (18059835424143609286576056900891029245121 : Int) * 1099511627776 < ((804288083490 : Int)+1) * 24688913651909291369707167122382006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102631246693390021175787497072602669103 rfl
  have hBridge20 : (rdn (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK)) = N3.frac (804288083490) 1099511627776 := root129_rdn_cert (804288083490 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G017082E2LogDown = N3.frac (402144041745) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (804288083490 : Int) * 549755813888 = (402144041745 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK)) = q11EdgeS002G017082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G017082E2LogUp_exact : rup (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK) = q11EdgeS002G017082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G017082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G017082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G017082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G017082E2LogArgument = N3.frac (18059835424143609286576056900891029245121) (98755654607637165478828668489528025000000) := rfl
  have hInt18 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18059835424143609286576056900891029245121 : Int) * 4 * (24688913651909291369707167122382006250000 : Int) = (18059835424143609286576056900891029245121 : Int) * 98755654607637165478828668489528025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK) = N3.frac (18059835424143609286576056900891029245121) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24688913651909291369707167122382006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((804288083491 : Int)-1) * 24688913651909291369707167122382006250000 < (18059835424143609286576056900891029245121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22586282405215901348531379625309403580895 rfl
  have hInt26 : (18059835424143609286576056900891029245121 : Int) * 1099511627776 ≤ (804288083491 : Int) * 24688913651909291369707167122382006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2102631246693390021175787497072602669104 rfl
  have hBridge27 : (rup (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK)) = N3.frac (804288083491) 1099511627776 := root129_rup_cert (804288083491 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G017082E2LogUp = N3.frac (804288083491) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (804288083491 : Int) * 1099511627776 = (804288083491 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G017082E2LogArgument / pow2z q11EdgeS002G017082E2LogK)) = q11EdgeS002G017082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G017082E2LogY_exact : logCoordinate q11EdgeS002G017082E2LogDown = q11EdgeS002G017082E2LogY := by
  have hBridge1 : q11EdgeS002G017082E2LogDown = N3.frac (402144041745) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((402144041745 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-147611772143 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082E2LogDown - (1 : Rat)) = N3.frac (-147611772143) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((402144041745 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (951899855633 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082E2LogDown + (1 : Rat)) = N3.frac (951899855633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-147611772143 : Int) * 549755813888 * (951899855633 : Int) = (-147611772143 : Int) * 549755813888 * (951899855633 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082E2LogDown - (1 : Rat)) / (q11EdgeS002G017082E2LogDown + (1 : Rat))) = N3.frac (-147611772143) (951899855633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082E2LogDown = ((q11EdgeS002G017082E2LogDown - (1 : Rat)) / (q11EdgeS002G017082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082E2LogDown = N3.frac (-147611772143) (951899855633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt23 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-147611772143 : Int) * 951899855633 = (-147611772143 : Int) * 951899855633 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082E2LogDown = q11EdgeS002G017082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082E2LogH0 : Rat := ((193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532 : Rat) / 192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435)
def q11EdgeS002G017082E2LogH1 : Rat := ((71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753 : Rat) / 212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915)
def q11EdgeS002G017082E2LogH2 : Rat := ((47689658968977687125200193362832803319879494773373210725284877777730321952 : Rat) / 234346309985810811754373280119293173472043627789040207546289969789092422235)
def q11EdgeS002G017082E2LogH3 : Rat := ((7530296143521808702928849165985332147691560317549 : Rat) / 51725606697080436394020545107878367745738959527423)
def q11EdgeS002G017082E2LogH4 : Rat := ((923940891288378292495420 : Rat) / 8155020016387136176476201)
def q11EdgeS002G017082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082E2LogP1 : Rat := ((21789235275196950812449 : Rat) / 906113335154126241830689)
def q11EdgeS002G017082E2LogP2 : Rat := ((474770773877887140805146109499474321173377601 : Rat) / 821041376144133911016199128696482027710142214721)
def q11EdgeS002G017082E2LogP3 : Rat := ((10344892093812613520542671849332061659133711598897584756506408554849 : Rat) / 743956539637494640490073905140613249117598818377905420781872919965372769)
def q11EdgeS002G017082E2LogP4 : Rat := ((225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201 : Rat) / 674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841)
def q11EdgeS002G017082E2LogP5 : Rat := ((4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249 : Rat) / 610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449)
def q11EdgeS002G017082E2LogP6 : Rat := ((107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801 : Rat) / 553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361)
theorem q11EdgeS002G017082E2LogH6_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 6 0 = q11EdgeS002G017082E2LogH6 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082E2LogH5_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 5 1 = q11EdgeS002G017082E2LogH5 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21789235275196950812449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 906113335154126241830689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH6)) = q11EdgeS002G017082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 5 0 q11EdgeS002G017082E2LogH6 q11EdgeS002G017082E2LogH5 q11EdgeS002G017082E2LogH6_exact hBridge32
theorem q11EdgeS002G017082E2LogH4_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 4 2 = q11EdgeS002G017082E2LogH4 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH4 = N3.frac (923940891288378292495420) (8155020016387136176476201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21789235275196950812449 : Int) * (1 : Int) * (906113335154126241830689 : Int) = (1980839570472450073859 : Int) * 906113335154126241830689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH5) = N3.frac (1980839570472450073859) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8155020016387136176476201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 906113335154126241830689 + (1980839570472450073859 : Int) * 9) * (8155020016387136176476201 : Int) = (923940891288378292495420 : Int) * 9 * 906113335154126241830689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH5)) = N3.frac (923940891288378292495420) (8155020016387136176476201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8155020016387136176476201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8155020016387136176476201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (923940891288378292495420 : Int) * 8155020016387136176476201 = (923940891288378292495420 : Int) * 8155020016387136176476201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH5)) = q11EdgeS002G017082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 4 1 q11EdgeS002G017082E2LogH5 q11EdgeS002G017082E2LogH4 q11EdgeS002G017082E2LogH5_exact hBridge32
theorem q11EdgeS002G017082E2LogH3_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 3 3 = q11EdgeS002G017082E2LogH3 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH3 = N3.frac (7530296143521808702928849165985332147691560317549) (51725606697080436394020545107878367745738959527423) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E2LogH4 = N3.frac (923940891288378292495420) (8155020016387136176476201) := rfl
  have hInt19 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8155020016387136176476201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7389372385297205199145792158268338249391279932489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21789235275196950812449 : Int) * (923940891288378292495420 : Int) * (7389372385297205199145792158268338249391279932489 : Int) = (20131965460657643397579572530999128328611483580 : Int) * 906113335154126241830689 * 8155020016387136176476201 := rfl
  have hBridge23 : ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH4) = N3.frac (20131965460657643397579572530999128328611483580) (7389372385297205199145792158268338249391279932489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7389372385297205199145792158268338249391279932489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51725606697080436394020545107878367745738959527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7389372385297205199145792158268338249391279932489 + (20131965460657643397579572530999128328611483580 : Int) * 7) * (51725606697080436394020545107878367745738959527423 : Int) = (7530296143521808702928849165985332147691560317549 : Int) * 7 * 7389372385297205199145792158268338249391279932489 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH4)) = N3.frac (7530296143521808702928849165985332147691560317549) (51725606697080436394020545107878367745738959527423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51725606697080436394020545107878367745738959527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51725606697080436394020545107878367745738959527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7530296143521808702928849165985332147691560317549 : Int) * 51725606697080436394020545107878367745738959527423 = (7530296143521808702928849165985332147691560317549 : Int) * 51725606697080436394020545107878367745738959527423 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH4)) = q11EdgeS002G017082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 3 2 q11EdgeS002G017082E2LogH4 q11EdgeS002G017082E2LogH3 q11EdgeS002G017082E2LogH4_exact hBridge32
theorem q11EdgeS002G017082E2LogH2_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 2 4 = q11EdgeS002G017082E2LogH2 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH2 = N3.frac (47689658968977687125200193362832803319879494773373210725284877777730321952) (234346309985810811754373280119293173472043627789040207546289969789092422235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E2LogH3 = N3.frac (7530296143521808702928849165985332147691560317549) (51725606697080436394020545107878367745738959527423) := rfl
  have hInt19 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51725606697080436394020545107878367745738959527423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46869261997162162350874656023858634694408725557808041509257993957818484447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21789235275196950812449 : Int) * (7530296143521808702928849165985332147691560317549 : Int) * (46869261997162162350874656023858634694408725557808041509257993957818484447 : Int) = (164079394363104954865107467794833725094153843113033843205376763982367501 : Int) * 906113335154126241830689 * 51725606697080436394020545107878367745738959527423 := rfl
  have hBridge23 : ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH3) = N3.frac (164079394363104954865107467794833725094153843113033843205376763982367501) (46869261997162162350874656023858634694408725557808041509257993957818484447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46869261997162162350874656023858634694408725557808041509257993957818484447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234346309985810811754373280119293173472043627789040207546289969789092422235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46869261997162162350874656023858634694408725557808041509257993957818484447 + (164079394363104954865107467794833725094153843113033843205376763982367501 : Int) * 5) * (234346309985810811754373280119293173472043627789040207546289969789092422235 : Int) = (47689658968977687125200193362832803319879494773373210725284877777730321952 : Int) * 5 * 46869261997162162350874656023858634694408725557808041509257993957818484447 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH3)) = N3.frac (47689658968977687125200193362832803319879494773373210725284877777730321952) (234346309985810811754373280119293173472043627789040207546289969789092422235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234346309985810811754373280119293173472043627789040207546289969789092422235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234346309985810811754373280119293173472043627789040207546289969789092422235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47689658968977687125200193362832803319879494773373210725284877777730321952 : Int) * 234346309985810811754373280119293173472043627789040207546289969789092422235 = (47689658968977687125200193362832803319879494773373210725284877777730321952 : Int) * 234346309985810811754373280119293173472043627789040207546289969789092422235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH3)) = q11EdgeS002G017082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 2 3 q11EdgeS002G017082E2LogH3 q11EdgeS002G017082E2LogH2 q11EdgeS002G017082E2LogH3_exact hBridge32
theorem q11EdgeS002G017082E2LogH1_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 1 5 = q11EdgeS002G017082E2LogH1 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH1 = N3.frac (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753) (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E2LogH2 = N3.frac (47689658968977687125200193362832803319879494773373210725284877777730321952) (234346309985810811754373280119293173472043627789040207546289969789092422235) := rfl
  have hInt19 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234346309985810811754373280119293173472043627789040207546289969789092422235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21789235275196950812449 : Int) * (47689658968977687125200193362832803319879494773373210725284877777730321952 : Int) * (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) = (1039121199468961268075681289824518497289237214319160184803777096283221677738922909347668739580448 : Int) * 906113335154126241830689 * 234346309985810811754373280119293173472043627789040207546289969789092422235 := rfl
  have hBridge23 : ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH2) = N3.frac (1039121199468961268075681289824518497289237214319160184803777096283221677738922909347668739580448) (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 + (1039121199468961268075681289824518497289237214319160184803777096283221677738922909347668739580448 : Int) * 3) * (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) = (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753 : Int) * 3 * 212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH2)) = N3.frac (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753) (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753 : Int) * 212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 = (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753 : Int) * 212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH2)) = q11EdgeS002G017082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 1 4 q11EdgeS002G017082E2LogH2 q11EdgeS002G017082E2LogH1 q11EdgeS002G017082E2LogH2_exact hBridge32
theorem q11EdgeS002G017082E2LogH0_exact : hsum (q11EdgeS002G017082E2LogY ^ 2) 0 6 = q11EdgeS002G017082E2LogH0 := by
  have hBridge1 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt2 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge6 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge8 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E2LogH0 = N3.frac (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532) (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E2LogH1 = N3.frac (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753) (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915) := rfl
  have hInt19 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21789235275196950812449 : Int) * (71820560040237545722347367733972952376803322192535303126906220000970991291272406335946589995903753 : Int) * (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) = (1564915080313144468283263589593450368475140580723983168462904950416026327876533286073037943285548096505651414735358221097 : Int) * 906113335154126241830689 * 212344316522305753362815059332445301638542254934648428826307328714063308840600450279796763768969915 := rfl
  have hBridge23 : ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH1) = N3.frac (1564915080313144468283263589593450368475140580723983168462904950416026327876533286073037943285548096505651414735358221097) (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 + (1564915080313144468283263589593450368475140580723983168462904950416026327876533286073037943285548096505651414735358221097 : Int) * 1) * (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) = (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532 : Int) * 1 * 192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH1)) = N3.frac (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532) (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532 : Int) * 192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 = (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532 : Int) * 192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082E2LogY ^ 2) * q11EdgeS002G017082E2LogH1)) = q11EdgeS002G017082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 0 5 q11EdgeS002G017082E2LogH1 q11EdgeS002G017082E2LogH0 q11EdgeS002G017082E2LogH1_exact hBridge32
theorem q11EdgeS002G017082E2LogP0_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082E2LogP0 := by
  have hBridge1 : q11EdgeS002G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082E2LogP1_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082E2LogP1 := by
  have hBridge1 : q11EdgeS002G017082E2LogP1 = N3.frac (21789235275196950812449) (906113335154126241830689) := rfl
  have hBridge2 : q11EdgeS002G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt4 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge8 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge10 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21789235275196950812449 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 1 * 906113335154126241830689 := rfl
  have hBridge15 : (q11EdgeS002G017082E2LogP0 * (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21789235275196950812449 : Int) * 906113335154126241830689 = (21789235275196950812449 : Int) * 906113335154126241830689 := rfl
  have hBridge19 : (q11EdgeS002G017082E2LogP0 * (q11EdgeS002G017082E2LogY ^ 2)) = q11EdgeS002G017082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 0 q11EdgeS002G017082E2LogP0 q11EdgeS002G017082E2LogP1 q11EdgeS002G017082E2LogP0_exact hBridge19
theorem q11EdgeS002G017082E2LogP2_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082E2LogP2 := by
  have hBridge1 : q11EdgeS002G017082E2LogP2 = N3.frac (474770773877887140805146109499474321173377601) (821041376144133911016199128696482027710142214721) := rfl
  have hBridge2 : q11EdgeS002G017082E2LogP1 = N3.frac (21789235275196950812449) (906113335154126241830689) := rfl
  have hBridge3 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt4 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge8 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge10 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge9.trans hBridge8
  have hInt11 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (821041376144133911016199128696482027710142214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21789235275196950812449 : Int) * (21789235275196950812449 : Int) * (821041376144133911016199128696482027710142214721 : Int) = (474770773877887140805146109499474321173377601 : Int) * 906113335154126241830689 * 906113335154126241830689 := rfl
  have hBridge15 : (q11EdgeS002G017082E2LogP1 * (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (474770773877887140805146109499474321173377601) (821041376144133911016199128696482027710142214721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (821041376144133911016199128696482027710142214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (821041376144133911016199128696482027710142214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474770773877887140805146109499474321173377601 : Int) * 821041376144133911016199128696482027710142214721 = (474770773877887140805146109499474321173377601 : Int) * 821041376144133911016199128696482027710142214721 := rfl
  have hBridge19 : (q11EdgeS002G017082E2LogP1 * (q11EdgeS002G017082E2LogY ^ 2)) = q11EdgeS002G017082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 1 q11EdgeS002G017082E2LogP1 q11EdgeS002G017082E2LogP2 q11EdgeS002G017082E2LogP1_exact hBridge19
theorem q11EdgeS002G017082E2LogP3_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082E2LogP3 := by
  have hBridge1 : q11EdgeS002G017082E2LogP3 = N3.frac (10344892093812613520542671849332061659133711598897584756506408554849) (743956539637494640490073905140613249117598818377905420781872919965372769) := rfl
  have hBridge2 : q11EdgeS002G017082E2LogP2 = N3.frac (474770773877887140805146109499474321173377601) (821041376144133911016199128696482027710142214721) := rfl
  have hBridge3 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt4 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge8 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge10 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge9.trans hBridge8
  have hInt11 : (821041376144133911016199128696482027710142214721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (743956539637494640490073905140613249117598818377905420781872919965372769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474770773877887140805146109499474321173377601 : Int) * (21789235275196950812449 : Int) * (743956539637494640490073905140613249117598818377905420781872919965372769 : Int) = (10344892093812613520542671849332061659133711598897584756506408554849 : Int) * 821041376144133911016199128696482027710142214721 * 906113335154126241830689 := rfl
  have hBridge15 : (q11EdgeS002G017082E2LogP2 * (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (10344892093812613520542671849332061659133711598897584756506408554849) (743956539637494640490073905140613249117598818377905420781872919965372769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (743956539637494640490073905140613249117598818377905420781872919965372769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (743956539637494640490073905140613249117598818377905420781872919965372769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10344892093812613520542671849332061659133711598897584756506408554849 : Int) * 743956539637494640490073905140613249117598818377905420781872919965372769 = (10344892093812613520542671849332061659133711598897584756506408554849 : Int) * 743956539637494640490073905140613249117598818377905420781872919965372769 := rfl
  have hBridge19 : (q11EdgeS002G017082E2LogP2 * (q11EdgeS002G017082E2LogY ^ 2)) = q11EdgeS002G017082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 2 q11EdgeS002G017082E2LogP2 q11EdgeS002G017082E2LogP3 q11EdgeS002G017082E2LogP2_exact hBridge19
theorem q11EdgeS002G017082E2LogP4_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082E2LogP4 := by
  have hBridge1 : q11EdgeS002G017082E2LogP4 = N3.frac (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201) (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841) := rfl
  have hBridge2 : q11EdgeS002G017082E2LogP3 = N3.frac (10344892093812613520542671849332061659133711598897584756506408554849) (743956539637494640490073905140613249117598818377905420781872919965372769) := rfl
  have hBridge3 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt4 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge8 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge10 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge9.trans hBridge8
  have hInt11 : (743956539637494640490073905140613249117598818377905420781872919965372769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10344892093812613520542671849332061659133711598897584756506408554849 : Int) * (21789235275196950812449 : Int) * (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 : Int) = (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201 : Int) * 743956539637494640490073905140613249117598818377905420781872919965372769 * 906113335154126241830689 := rfl
  have hBridge15 : (q11EdgeS002G017082E2LogP3 * (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201) (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201 : Int) * 674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 = (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201 : Int) * 674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 := rfl
  have hBridge19 : (q11EdgeS002G017082E2LogP3 * (q11EdgeS002G017082E2LogY ^ 2)) = q11EdgeS002G017082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 3 q11EdgeS002G017082E2LogP3 q11EdgeS002G017082E2LogP4 q11EdgeS002G017082E2LogP3_exact hBridge19
theorem q11EdgeS002G017082E2LogP5_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082E2LogP5 := by
  have hBridge1 : q11EdgeS002G017082E2LogP5 = N3.frac (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249) (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449) := rfl
  have hBridge2 : q11EdgeS002G017082E2LogP4 = N3.frac (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201) (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841) := rfl
  have hBridge3 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt4 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge8 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge10 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge9.trans hBridge8
  have hInt11 : (674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225407287728607842664323953561050564463770445574126452289699457177415378102227634528515201 : Int) * (21789235275196950812449 : Int) * (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 : Int) = (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249 : Int) * 674108941340653185278777966134746989328705571221106123258118503854169234414604604062846869107841 * 906113335154126241830689 := rfl
  have hBridge15 : (q11EdgeS002G017082E2LogP4 * (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249) (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249 : Int) * 610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 = (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249 : Int) * 610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 := rfl
  have hBridge19 : (q11EdgeS002G017082E2LogP4 * (q11EdgeS002G017082E2LogY ^ 2)) = q11EdgeS002G017082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 4 q11EdgeS002G017082E2LogP4 q11EdgeS002G017082E2LogP5 q11EdgeS002G017082E2LogP4_exact hBridge19
theorem q11EdgeS002G017082E2LogP6_exact : (q11EdgeS002G017082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082E2LogP6 := by
  have hBridge1 : q11EdgeS002G017082E2LogP6 = N3.frac (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801) (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361) := rfl
  have hBridge2 : q11EdgeS002G017082E2LogP5 = N3.frac (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249) (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449) := rfl
  have hBridge3 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hInt4 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge8 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge10 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge9.trans hBridge8
  have hInt11 : (610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4911452425062650780473212295392356592713829107599333358822982872510409434277647173399711667400045788894596537249 : Int) * (21789235275196950812449 : Int) * (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 : Int) = (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801 : Int) * 610819101095396506504625665923893092701859459234043836640874792244457540804564468620027556453747682798307759808004332449 * 906113335154126241830689 := rfl
  have hBridge15 : (q11EdgeS002G017082E2LogP5 * (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801) (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801 : Int) * 553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 = (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801 : Int) * 553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 := rfl
  have hBridge19 : (q11EdgeS002G017082E2LogP5 * (q11EdgeS002G017082E2LogY ^ 2)) = q11EdgeS002G017082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2LogY ^ 2) 5 q11EdgeS002G017082E2LogP5 q11EdgeS002G017082E2LogP6 q11EdgeS002G017082E2LogP5_exact hBridge19
def q11EdgeS002G017082E2LogPositive : QI := ⟨((-233503040963 : Rat) / 137438953472), ((-934012163783 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082E2LogPositive_exact : logPos q11EdgeS002G017082E2LogArgument q11EdgeS002G017082E2LogK = q11EdgeS002G017082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082E2LogArgument q11EdgeS002G017082E2LogK q11EdgeS002G017082E2LogDown q11EdgeS002G017082E2LogUp q11EdgeS002G017082E2LogY q11EdgeS002G017082E2LogH0 q11EdgeS002G017082E2LogP6 q11EdgeS002G017082E2LogPositive
    q11EdgeS002G017082E2LogDown_exact q11EdgeS002G017082E2LogUp_exact q11EdgeS002G017082E2LogY_exact q11EdgeS002G017082E2LogH0_exact q11EdgeS002G017082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E2LogDown = N3.frac (402144041745) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G017082E2LogUp = N3.frac (804288083491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082E2LogY = N3.frac (-147611772143) (951899855633) := rfl
  have hBridge7 : q11EdgeS002G017082E2LogH0 = N3.frac (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532) (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435) := rfl
  have hBridge8 : q11EdgeS002G017082E2LogP6 = N3.frac (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801) (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (402144041745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402144041744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (951899855633 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951899855632 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-147611772143 : Int) * 1 < (0 : Int) * 951899855633 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147611772142 rfl
  have hBridge16 : q11EdgeS002G017082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082E2LogY) = N3.frac (147611772143) (951899855633) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-147611772143) (951899855633))
  have hInt18 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-147611772143 : Int) * (193972931925363044017240348355619774569560870239447791710338464507420151681314340901381718226216068177972595754256722942532 : Int) * (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) = (-28632688229276339936025761665135690897307045081354157280091005680277796162748670839892983424674036384972243976175592609318914067486076 : Int) * 951899855633 * 192408016845049899548957084766026324201085729658723808541875559557004125353437807615308680282930520081466944339521364721435 := rfl
  have hBridge22 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0) = N3.frac (-28632688229276339936025761665135690897307045081354157280091005680277796162748670839892983424674036384972243976175592609318914067486076) (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-28632688229276339936025761665135690897307045081354157280091005680277796162748670839892983424674036384972243976175592609318914067486076 : Int) * (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) = (-57265376458552679872051523330271381794614090162708314560182011360555592325497341679785966849348072769944487952351185218637828134972152 : Int) * 1 * 183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) = N3.frac (-57265376458552679872051523330271381794614090162708314560182011360555592325497341679785966849348072769944487952351185218637828134972152) (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526849281855381315838075271055409794831805452954742797144423347118656612887804498662836741110335760880969411689714005693217483223135574223268624805651074513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147611772143 : Int) * (107016792432626719016313898900266619341597353981784875025049404231415615569169840860935656218383386834314129611941354188112252641412801 : Int) * (526849281855381315838075271055409794831805452954742797144423347118656612887804498662836741110335760880969411689714005693217483223135574223268624805651074513 : Int) = (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * 951899855633 * 553471332869395134146488709298818458004338459572510967800309103420402296859988328026863844274176244575030268151180510426194171574230005126727361 := rfl
  have hBridge32 : ((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) = N3.frac (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543) (526849281855381315838075271055409794831805452954742797144423347118656612887804498662836741110335760880969411689714005693217483223135574223268624805651074513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (951899855633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-147611772143 : Int) * (-147611772143 : Int) * (906113335154126241830689 : Int) = (21789235275196950812449 : Int) * 951899855633 * 951899855633 := rfl
  have hBridge37 : (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) = N3.frac (21789235275196950812449) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082E2LogY ^ 2) = (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogY) := pow_two q11EdgeS002G017082E2LogY
  have hBridge39 : (q11EdgeS002G017082E2LogY ^ 2) = N3.frac (21789235275196950812449) (906113335154126241830689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 906113335154126241830689 - (21789235275196950812449 : Int) * 1) * (906113335154126241830689 : Int) = (884324099878929291018240 : Int) * 1 * 906113335154126241830689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2)) = N3.frac (884324099878929291018240) (906113335154126241830689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (526849281855381315838075271055409794831805452954742797144423347118656612887804498662836741110335760880969411689714005693217483223135574223268624805651074513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (906113335154126241830689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (514180179093569721691643608874487252518861959483275677444883335445182978785364333858467074634317086761338666905804549269876195139867116524738606606141358080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (884324099878929291018240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * 906113335154126241830689 * (514180179093569721691643608874487252518861959483275677444883335445182978785364333858467074634317086761338666905804549269876195139867116524738606606141358080 : Int) = (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * 526849281855381315838075271055409794831805452954742797144423347118656612887804498662836741110335760880969411689714005693217483223135574223268624805651074513 * (884324099878929291018240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))) = N3.frac (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543) (514180179093569721691643608874487252518861959483275677444883335445182978785364333858467074634317086761338666905804549269876195139867116524738606606141358080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (514180179093569721691643608874487252518861959483275677444883335445182978785364333858467074634317086761338666905804549269876195139867116524738606606141358080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * (257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 : Int) = (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * 1 * 514180179093569721691643608874487252518861959483275677444883335445182978785364333858467074634317086761338666905804549269876195139867116524738606606141358080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2)))) = N3.frac (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543) (257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G017082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G017082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G017082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G017082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((804288083491 : Int) * 549755813888 - (402144041745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G017082E2LogUp - q11EdgeS002G017082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (804288083490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (402144041745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (804288083490 : Int) = (1 : Int) * 1099511627776 * (402144041745 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082E2LogUp - q11EdgeS002G017082E2LogDown) / q11EdgeS002G017082E2LogDown) = N3.frac (1) (804288083490) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (599876875609164675306917543686901794605338952730488290352363891352713475249591722834878253740036601221561778056771974148188894329844969278861707707164917760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-57265376458552679872051523330271381794614090162708314560182011360555592325497341679785966849348072769944487952351185218637828134972152 : Int) * 257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 - (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * 183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355) * (599876875609164675306917543686901794605338952730488290352363891352713475249591722834878253740036601221561778056771974148188894329844969278861707707164917760 : Int) = (-187559824077369249562669180507237473721791378119714475185146248008550645271846982270710021973903210181162868330345498855158234213405688481269088501406769091 : Int) * 183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 * 257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) = N3.frac (-187559824077369249562669180507237473721791378119714475185146248008550645271846982270710021973903210181162868330345498855158234213405688481269088501406769091) (599876875609164675306917543686901794605338952730488290352363891352713475249591722834878253740036601221561778056771974148188894329844969278861707707164917760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (599876875609164675306917543686901794605338952730488290352363891352713475249591722834878253740036601221561778056771974148188894329844969278861707707164917760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57208716927448718577090982788744143925222296975182370219456090102454516911467716487396073698047313806682756238629529394930734093651291778455897112576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-187559824077369249562669180507237473721791378119714475185146248008550645271846982270710021973903210181162868330345498855158234213405688481269088501406769091 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 599876875609164675306917543686901794605338952730488290352363891352713475249591722834878253740036601221561778056771974148188894329844969278861707707164917760) * (57208716927448718577090982788744143925222296975182370219456090102454516911467716487396073698047313806682756238629529394930734093651291778455897112576000000000000000000000 : Int) = (-97195220384652356024096857357782166832752295490878009634929028193057113026505178726620330854631429335959595914204141578413119726835480108890632177873980776728868868003411 : Int) * 599876875609164675306917543686901794605338952730488290352363891352713475249591722834878253740036601221561778056771974148188894329844969278861707707164917760 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogK : Rat) * L2.hi)) = N3.frac (-97195220384652356024096857357782166832752295490878009634929028193057113026505178726620330854631429335959595914204141578413119726835480108890632177873980776728868868003411) (57208716927448718577090982788744143925222296975182370219456090102454516911467716487396073698047313806682756238629529394930734093651291778455897112576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-57265376458552679872051523330271381794614090162708314560182011360555592325497341679785966849348072769944487952351185218637828134972152 : Int) * 257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 + (15796938380039621926409812344230094496200785297610942744641324074725621887728381804832005035492189545203403393963256186294484596210676266815402543 : Int) * 183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355) * (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 : Int) = (-562679472010950611367452834551975048346152811412332431388885545600673398769382240383932720654061560046597951358188849049989116032094281096857797768804671671 : Int) * 183153163457434831511333400804493001590091160123995659710031277377363320357922884169256360762053315659717991715652033614653115760593355 * 257090089546784860845821804437243626259430979741637838722441667722591489392682166929233537317158543380669333452902274634938097569933558262369303303070679040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) = N3.frac (-562679472010950611367452834551975048346152811412332431388885545600673398769382240383932720654061560046597951358188849049989116032094281096857797768804671671) (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (804288083490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-562679472010950611367452834551975048346152811412332431388885545600673398769382240383932720654061560046597951358188849049989116032094281096857797768804671671 : Int) * 804288083490 + (1 : Int) * 1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280) * (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 : Int) = (-562679472008713066557614968199925420727144078877746639302439293047285226881103825844136098995048007127520983170265354823495891027462593136463129323564015799 : Int) * 1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 * 804288083490 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogUp - q11EdgeS002G017082E2LogDown) / q11EdgeS002G017082E2LogDown)) = N3.frac (-562679472008713066557614968199925420727144078877746639302439293047285226881103825844136098995048007127520983170265354823495891027462593136463129323564015799) (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (171626150782346155731272948366232431775666890925547110658368270307363550734403149462188221094141941420048268715888588184792202280953875335367691337728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-562679472008713066557614968199925420727144078877746639302439293047285226881103825844136098995048007127520983170265354823495891027462593136463129323564015799 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280) * (171626150782346155731272948366232431775666890925547110658368270307363550734403149462188221094141941420048268715888588184792202280953875335367691337728000000000000000000000 : Int) = (-291585661132652490994997954792821103341534668841912154951861260919775201968180611070368666993009662215091532327343396896598365844678126103169425606704354926920351201803527 : Int) * 1799630626827494025920752631060705383816016858191464871057091674058140425748775168504634761220109803664685334170315922444566682989534907836585123121494753280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogUp - q11EdgeS002G017082E2LogDown) / q11EdgeS002G017082E2LogDown)) + ((q11EdgeS002G017082E2LogK : Rat) * L2.lo)) = N3.frac (-291585661132652490994997954792821103341534668841912154951861260919775201968180611070368666993009662215091532327343396896598365844678126103169425606704354926920351201803527) (171626150782346155731272948366232431775666890925547110658368270307363550734403149462188221094141941420048268715888588184792202280953875335367691337728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57208716927448718577090982788744143925222296975182370219456090102454516911467716487396073698047313806682756238629529394930734093651291778455897112576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1868024327704 : Int) * 57208716927448718577090982788744143925222296975182370219456090102454516911467716487396073698047313806682756238629529394930734093651291778455897112576000000000000000000000 ≤ (-97195220384652356024096857357782166832752295490878009634929028193057113026505178726620330854631429335959595914204141578413119726835480108890632177873980776728868868003411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29668243978463506243261838876522190439854568848866359404025108274656685068000078252590373601218670481843895845619247092890895184410999482072628787412570330319088269656064 rfl
  have hInt115 : (-97195220384652356024096857357782166832752295490878009634929028193057113026505178726620330854631429335959595914204141578413119726835480108890632177873980776728868868003411 : Int) * 1099511627776 < ((-1868024327704 : Int)+1) * 57208716927448718577090982788744143925222296975182370219456090102454516911467716487396073698047313806682756238629529394930734093651291778455897112576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27540472948985212333829143912221953485367728126316010815430981827797831843467638234805700096828643324838860393010282302039838909240292296383268325163429669680911730343935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogK : Rat) * L2.hi))) = N3.frac (-1868024327704) 1099511627776 := root129_rdn_cert (-1868024327704 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (171626150782346155731272948366232431775666890925547110658368270307363550734403149462188221094141941420048268715888588184792202280953875335367691337728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1868024327566 : Int)-1) * 171626150782346155731272948366232431775666890925547110658368270307363550734403149462188221094141941420048268715888588184792202280953875335367691337728000000000000000000000 < (-291585661132652490994997954792821103341534668841912154951861260919775201968180611070368666993009662215091532327343396896598365844678126103169425606704354926920351201803527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852296087229376723257442752251105872733345657212887543802005205509652047730675861088208626359718608838517281338814320298966215767362314116233061535127403406161292034047 rfl
  have hInt119 : (-291585661132652490994997954792821103341534668841912154951861260919775201968180611070368666993009662215091532327343396896598365844678126103169425606704354926920351201803527 : Int) * 1099511627776 ≤ (-1868024327566 : Int) * 171626150782346155731272948366232431775666890925547110658368270307363550734403149462188221094141941420048268715888588184792202280953875335367691337728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170773854695116779008015505613981325902933545268334223114566265101853898686672473601100012467782222811209751434549773864493236065186513021251458276192872596593838707965952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogUp - q11EdgeS002G017082E2LogDown) / q11EdgeS002G017082E2LogDown)) + ((q11EdgeS002G017082E2LogK : Rat) * L2.lo))) = N3.frac (-1868024327566) 1099511627776 := root129_rup_cert (-1868024327566 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082E2LogPositive.lo = N3.frac (-233503040963) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G017082E2LogPositive.hi = N3.frac (-934012163783) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1868024327704 : Int) * 137438953472 = (-233503040963 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogK : Rat) * L2.hi))) = q11EdgeS002G017082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1868024327566 : Int) * 549755813888 = (-934012163783 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082E2LogY * q11EdgeS002G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E2LogY) * q11EdgeS002G017082E2LogP6) / ((1 : Rat) - (q11EdgeS002G017082E2LogY ^ 2))))) + ((q11EdgeS002G017082E2LogUp - q11EdgeS002G017082E2LogDown) / q11EdgeS002G017082E2LogDown)) + ((q11EdgeS002G017082E2LogK : Rat) * L2.lo))) = q11EdgeS002G017082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082E2LogValue : QI := ⟨((-233503040963 : Rat) / 137438953472), ((-934012163783 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082E2LogValue_exact : logI q11EdgeS002G017082E2LogArgument = q11EdgeS002G017082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082E2LogArgument q11EdgeS002G017082E2LogK q11EdgeS002G017082E2LogPositive q11EdgeS002G017082E2LogValue q11EdgeS002G017082E2LogK_exact q11EdgeS002G017082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E2LogArgument = N3.frac (18059835424143609286576056900891029245121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (18059835424143609286576056900891029245121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18059835424143609286576056900891029245120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082E2LogPositive.lo = N3.frac (-233503040963) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G017082E2LogPositive.hi = N3.frac (-934012163783) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G017082E2LogValue.lo = N3.frac (-233503040963) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G017082E2LogValue.hi = N3.frac (-934012163783) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-233503040963 : Int) * 137438953472 = (-233503040963 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G017082E2LogPositive.lo = q11EdgeS002G017082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-934012163783 : Int) * 549755813888 = (-934012163783 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G017082E2LogPositive.hi = q11EdgeS002G017082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082E2AtanMagnitude : Rat := ((123228282039351227489 : Rat) / 53615538137500000000)
def q11EdgeS002G017082E2AtanReduced : Rat := ((53615538137500000000 : Rat) / 123228282039351227489)
def q11EdgeS002G017082E2AtanRatio : Rat := ((-15997205764351227489 : Rat) / 300072102216202454978)
def q11EdgeS002G017082E2AtanDown : Rat := ((-58616291285 : Rat) / 1099511627776)
def q11EdgeS002G017082E2AtanUp : Rat := ((-14654072821 : Rat) / 274877906944)
def q11EdgeS002G017082E2AtanIndex : Nat := 2
theorem q11EdgeS002G017082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082E2AtanArgument = q11EdgeS002G017082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082E2AtanArgument = N3.frac (123228282039351227489) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (123228282039351227489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123228282039351227489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082E2AtanMagnitude = N3.frac (123228282039351227489) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123228282039351227489 : Int) * 53615538137500000000 = (123228282039351227489 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082E2AtanArgument = q11EdgeS002G017082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082E2AtanMagnitude = q11EdgeS002G017082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G017082E2AtanMagnitude = N3.frac (123228282039351227489) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (123228282039351227489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69612743901851227488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (123228282039351227489 : Int) = (53615538137500000000 : Int) * 1 * (123228282039351227489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082E2AtanMagnitude) = N3.frac (53615538137500000000) (123228282039351227489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082E2AtanReduced = N3.frac (53615538137500000000) (123228282039351227489) := rfl
  have hInt14 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 123228282039351227489 = (53615538137500000000 : Int) * 123228282039351227489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082E2AtanMagnitude) = q11EdgeS002G017082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082E2AtanIndex_exact : atIdx q11EdgeS002G017082E2AtanReduced = q11EdgeS002G017082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G017082E2AtanReduced = N3.frac (53615538137500000000) (123228282039351227489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (123228282039351227489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123228282039351227488 rfl
  have hInt12 : (1 : Int) * 123228282039351227489 ≤ (53615538137500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305696023060648772511 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G017082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (123228282039351227489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123228282039351227488 rfl
  have hInt24 : (3 : Int) * 123228282039351227489 ≤ (53615538137500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59239458981946317533 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G017082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (123228282039351227489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123228282039351227488 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (53615538137500000000 : Int) * 8 < (5 : Int) * 123228282039351227489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187217105096756137444 rfl
  have hBridge37 : q11EdgeS002G017082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G017082E2AtanIndex]
theorem q11EdgeS002G017082E2AtanRatio_exact : (q11EdgeS002G017082E2AtanReduced - (q11EdgeS002G017082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082E2AtanReduced * ((q11EdgeS002G017082E2AtanIndex : Rat) / 4)) = q11EdgeS002G017082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G017082E2AtanReduced = N3.frac (53615538137500000000) (123228282039351227489) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G017082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G017082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G017082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246456564078702454978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 2 - (1 : Int) * 123228282039351227489) * (246456564078702454978 : Int) = (-15997205764351227489 : Int) * 123228282039351227489 * 2 := rfl
  have hBridge16 : (q11EdgeS002G017082E2AtanReduced - ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15997205764351227489) (246456564078702454978) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (1 : Int) * (123228282039351227489 : Int) = (26807769068750000000 : Int) * 123228282039351227489 * 2 := rfl
  have hBridge22 : (q11EdgeS002G017082E2AtanReduced * ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (26807769068750000000) (123228282039351227489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 123228282039351227489 + (26807769068750000000 : Int) * 1) * (123228282039351227489 : Int) = (150036051108101227489 : Int) * 1 * 123228282039351227489 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082E2AtanReduced * ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (150036051108101227489) (123228282039351227489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (246456564078702454978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (123228282039351227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300072102216202454978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150036051108101227489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15997205764351227489 : Int) * 123228282039351227489 * (300072102216202454978 : Int) = (-15997205764351227489 : Int) * 246456564078702454978 * (150036051108101227489 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082E2AtanReduced - ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082E2AtanReduced * ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15997205764351227489) (300072102216202454978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082E2AtanRatio = N3.frac (-15997205764351227489) (300072102216202454978) := rfl
  have hInt35 : (300072102216202454978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (300072102216202454978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15997205764351227489 : Int) * 300072102216202454978 = (-15997205764351227489 : Int) * 300072102216202454978 := rfl
  have hBridge38 : ((q11EdgeS002G017082E2AtanReduced - ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082E2AtanReduced * ((q11EdgeS002G017082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082E2AtanDown_exact : rdn q11EdgeS002G017082E2AtanRatio = q11EdgeS002G017082E2AtanDown := by
  have hBridge1 : q11EdgeS002G017082E2AtanRatio = N3.frac (-15997205764351227489) (300072102216202454978) := rfl
  have hInt2 : 0 < (300072102216202454978 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-58616291285 : Int) * 300072102216202454978 ≤ (-15997205764351227489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177788738508479132266 rfl
  have hInt4 : (-15997205764351227489 : Int) * 1099511627776 < ((-58616291285 : Int)+1) * 300072102216202454978 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122283363707723322711 rfl
  have hBridge5 : (rdn q11EdgeS002G017082E2AtanRatio) = N3.frac (-58616291285) 1099511627776 := root129_rdn_cert (-58616291285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-58616291285 : Int) * 1099511627776 = (-58616291285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082E2AtanRatio) = q11EdgeS002G017082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082E2AtanUp_exact : rup q11EdgeS002G017082E2AtanRatio = q11EdgeS002G017082E2AtanUp := by
  have hBridge1 : q11EdgeS002G017082E2AtanRatio = N3.frac (-15997205764351227489) (300072102216202454978) := rfl
  have hInt2 : 0 < (300072102216202454978 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-58616291284 : Int)-1) * 300072102216202454978 < (-15997205764351227489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177788738508479132265 rfl
  have hInt4 : (-15997205764351227489 : Int) * 1099511627776 ≤ (-58616291284 : Int) * 300072102216202454978 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122283363707723322712 rfl
  have hBridge5 : (rup q11EdgeS002G017082E2AtanRatio) = N3.frac (-58616291284) 1099511627776 := root129_rup_cert (-58616291284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082E2AtanUp = N3.frac (-14654072821) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-58616291284 : Int) * 274877906944 = (-14654072821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082E2AtanRatio) = q11EdgeS002G017082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082E2AtanH0 : Rat := ((1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G017082E2AtanH1 : Rat := ((492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G017082E2AtanH2 : Rat := ((1221944840804206234601032425293447054233451619196090798407561501603970610893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G017082E2AtanH3 : Rat := ((144369570039617538033806212523519716932385482342799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G017082E2AtanH4 : Rat := ((13267261189324849219206911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082E2AtanP1 : Rat := ((3435869604007966951225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082E2AtanP2 : Rat := ((11805199935745863627101119602111821529000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082E2AtanP3 : Rat := ((40561127628466017357175387904777198008578968223619952902369515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082E2AtanP4 : Rat := ((139362745522934142709902315280787840749173623034244186796561403369850537617911250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082E2AtanP5 : Rat := ((478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082E2AtanP6 : Rat := ((1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082E2AtanH6_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 6 0 = q11EdgeS002G017082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082E2AtanH5_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 5 1 = q11EdgeS002G017082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3435869604007966951225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH6)) = q11EdgeS002G017082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E2AtanDown ^ 2) 5 0 q11EdgeS002G017082E2AtanH6 q11EdgeS002G017082E2AtanH5 q11EdgeS002G017082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_946d529103ba4755 : q11EdgeS002G017082E2AtanH4 = N3.frac (13267261189324849219206911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanH4_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 4 2 = q11EdgeS002G017082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH4 = N3.frac (13267261189324849219206911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_946d529103ba4755
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3435869604007966951225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3435869604007966951225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH5) = N3.frac (-3435869604007966951225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3435869604007966951225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267261189324849219206911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH5)) = N3.frac (13267261189324849219206911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267261189324849219206911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267261189324849219206911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH5)) = q11EdgeS002G017082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E2AtanDown ^ 2) 4 1 q11EdgeS002G017082E2AtanH5 q11EdgeS002G017082E2AtanH4 q11EdgeS002G017082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee680cec81051747 : q11EdgeS002G017082E2AtanH3 = N3.frac (144369570039617538033806212523519716932385482342799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanH3_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 3 3 = q11EdgeS002G017082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH3 = N3.frac (144369570039617538033806212523519716932385482342799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee680cec81051747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E2AtanH4 = N3.frac (13267261189324849219206911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_946d529103ba4755
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3435869604007966951225 : Int) * (13267261189324849219206911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45584579448835838336940845056043144793119915975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH4) = N3.frac (-45584579448835838336940845056043144793119915975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45584579448835838336940845056043144793119915975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144369570039617538033806212523519716932385482342799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH4)) = N3.frac (144369570039617538033806212523519716932385482342799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144369570039617538033806212523519716932385482342799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144369570039617538033806212523519716932385482342799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH4)) = q11EdgeS002G017082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E2AtanDown ^ 2) 3 2 q11EdgeS002G017082E2AtanH4 q11EdgeS002G017082E2AtanH3 q11EdgeS002G017082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5374b95fb268f976 : q11EdgeS002G017082E2AtanH2 = N3.frac (1221944840804206234601032425293447054233451619196090798407561501603970610893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanH2_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 2 4 = q11EdgeS002G017082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH2 = N3.frac (1221944840804206234601032425293447054233451619196090798407561501603970610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5374b95fb268f976
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E2AtanH3 = N3.frac (144369570039617538033806212523519716932385482342799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee680cec81051747
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3435869604007966951225 : Int) * (144369570039617538033806212523519716932385482342799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-496035017442821160038548544279095446998944267742627914142319178362978775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH3) = N3.frac (-496035017442821160038548544279095446998944267742627914142319178362978775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-496035017442821160038548544279095446998944267742627914142319178362978775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221944840804206234601032425293447054233451619196090798407561501603970610893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH3)) = N3.frac (1221944840804206234601032425293447054233451619196090798407561501603970610893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221944840804206234601032425293447054233451619196090798407561501603970610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221944840804206234601032425293447054233451619196090798407561501603970610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH3)) = q11EdgeS002G017082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E2AtanDown ^ 2) 2 3 q11EdgeS002G017082E2AtanH3 q11EdgeS002G017082E2AtanH2 q11EdgeS002G017082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_566e38dfa1e98635 : q11EdgeS002G017082E2AtanH1 = N3.frac (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanH1_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 1 5 = q11EdgeS002G017082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH1 = N3.frac (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_566e38dfa1e98635
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E2AtanH2 = N3.frac (1221944840804206234601032425293447054233451619196090798407561501603970610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5374b95fb268f976
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3435869604007966951225 : Int) * (1221944840804206234601032425293447054233451619196090798407561501603970610893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-839688627258705258351861575586012569338202457478725825737232939244652843566207317899063596938785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH2) = N3.frac (-839688627258705258351861575586012569338202457478725825737232939244652843566207317899063596938785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-839688627258705258351861575586012569338202457478725825737232939244652843566207317899063596938785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH2)) = N3.frac (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH2)) = q11EdgeS002G017082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E2AtanDown ^ 2) 1 4 q11EdgeS002G017082E2AtanH2 q11EdgeS002G017082E2AtanH1 q11EdgeS002G017082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e2fa11ede8b07ec : q11EdgeS002G017082E2AtanH0 = N3.frac (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanH0_exact : hsum (-q11EdgeS002G017082E2AtanDown ^ 2) 0 6 = q11EdgeS002G017082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge8 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (-3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E2AtanH0 = N3.frac (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e2fa11ede8b07ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E2AtanH1 = N3.frac (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_566e38dfa1e98635
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3435869604007966951225 : Int) * (492573316670471523774898152549580525903886542206908064032029378467688103811761759737405178485410271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1692417686493463900474386026568524873364203513277464609149831764316344006935247904332882517111363983463358367003171031975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH1) = N3.frac (-1692417686493463900474386026568524873364203513277464609149831764316344006935247904332882517111363983463358367003171031975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1692417686493463900474386026568524873364203513277464609149831764316344006935247904332882517111363983463358367003171031975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH1)) = N3.frac (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082E2AtanDown ^ 2)) * q11EdgeS002G017082E2AtanH1)) = q11EdgeS002G017082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E2AtanDown ^ 2) 0 5 q11EdgeS002G017082E2AtanH1 q11EdgeS002G017082E2AtanH0 q11EdgeS002G017082E2AtanH1_exact hBridge33
theorem q11EdgeS002G017082E2AtanP0_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cdbdabfe9dfd3ba3 : q11EdgeS002G017082E2AtanP1 = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanP1_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP1 = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdbdabfe9dfd3ba3
  have hBridge2 : q11EdgeS002G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge10 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3435869604007966951225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E2AtanP0 * (q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3435869604007966951225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3435869604007966951225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E2AtanP0 * (q11EdgeS002G017082E2AtanDown ^ 2)) = q11EdgeS002G017082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2AtanDown ^ 2) 0 q11EdgeS002G017082E2AtanP0 q11EdgeS002G017082E2AtanP1 q11EdgeS002G017082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea8cffb9e3190098 : q11EdgeS002G017082E2AtanP2 = N3.frac (11805199935745863627101119602111821529000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanP2_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP2 = N3.frac (11805199935745863627101119602111821529000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea8cffb9e3190098
  have hBridge2 : q11EdgeS002G017082E2AtanP1 = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdbdabfe9dfd3ba3
  have hBridge3 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge10 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3435869604007966951225 : Int) * (3435869604007966951225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11805199935745863627101119602111821529000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E2AtanP1 * (q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (11805199935745863627101119602111821529000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11805199935745863627101119602111821529000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11805199935745863627101119602111821529000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E2AtanP1 * (q11EdgeS002G017082E2AtanDown ^ 2)) = q11EdgeS002G017082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2AtanDown ^ 2) 1 q11EdgeS002G017082E2AtanP1 q11EdgeS002G017082E2AtanP2 q11EdgeS002G017082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35fbb31b92c7c7f2 : q11EdgeS002G017082E2AtanP3 = N3.frac (40561127628466017357175387904777198008578968223619952902369515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanP3_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP3 = N3.frac (40561127628466017357175387904777198008578968223619952902369515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35fbb31b92c7c7f2
  have hBridge2 : q11EdgeS002G017082E2AtanP2 = N3.frac (11805199935745863627101119602111821529000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea8cffb9e3190098
  have hBridge3 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge10 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11805199935745863627101119602111821529000625 : Int) * (3435869604007966951225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (40561127628466017357175387904777198008578968223619952902369515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E2AtanP2 * (q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (40561127628466017357175387904777198008578968223619952902369515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40561127628466017357175387904777198008578968223619952902369515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (40561127628466017357175387904777198008578968223619952902369515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E2AtanP2 * (q11EdgeS002G017082E2AtanDown ^ 2)) = q11EdgeS002G017082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2AtanDown ^ 2) 2 q11EdgeS002G017082E2AtanP2 q11EdgeS002G017082E2AtanP3 q11EdgeS002G017082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3e4e443fff70e86 : q11EdgeS002G017082E2AtanP4 = N3.frac (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanP4_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP4 = N3.frac (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3e4e443fff70e86
  have hBridge2 : q11EdgeS002G017082E2AtanP3 = N3.frac (40561127628466017357175387904777198008578968223619952902369515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35fbb31b92c7c7f2
  have hBridge3 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge10 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40561127628466017357175387904777198008578968223619952902369515625 : Int) * (3435869604007966951225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E2AtanP3 * (q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E2AtanP3 * (q11EdgeS002G017082E2AtanDown ^ 2)) = q11EdgeS002G017082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2AtanDown ^ 2) 3 q11EdgeS002G017082E2AtanP3 q11EdgeS002G017082E2AtanP4 q11EdgeS002G017082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_88c2318ce6a34ace : q11EdgeS002G017082E2AtanP5 = N3.frac (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanP5_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP5 = N3.frac (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88c2318ce6a34ace
  have hBridge2 : q11EdgeS002G017082E2AtanP4 = N3.frac (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3e4e443fff70e86
  have hBridge3 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge10 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139362745522934142709902315280787840749173623034244186796561403369850537617911250390625 : Int) * (3435869604007966951225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E2AtanP4 * (q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E2AtanP4 * (q11EdgeS002G017082E2AtanDown ^ 2)) = q11EdgeS002G017082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2AtanDown ^ 2) 4 q11EdgeS002G017082E2AtanP4 q11EdgeS002G017082E2AtanP5 q11EdgeS002G017082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01464a8a6dec7041 : q11EdgeS002G017082E2AtanP6 = N3.frac (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanP6_exact : (q11EdgeS002G017082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G017082E2AtanP6 = N3.frac (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01464a8a6dec7041
  have hBridge2 : q11EdgeS002G017082E2AtanP5 = N3.frac (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88c2318ce6a34ace
  have hBridge3 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58616291285 : Int) * (-58616291285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3435869604007966951225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E2AtanDown ^ 2) = (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanDown) := pow_two q11EdgeS002G017082E2AtanDown
  have hBridge10 : (q11EdgeS002G017082E2AtanDown ^ 2) = N3.frac (3435869604007966951225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478832221273346802026914858316340648273234848408735586241773817499000625922804981055523490680740871572265625 : Int) * (3435869604007966951225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E2AtanP5 * (q11EdgeS002G017082E2AtanDown ^ 2)) = N3.frac (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E2AtanP5 * (q11EdgeS002G017082E2AtanDown ^ 2)) = q11EdgeS002G017082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E2AtanDown ^ 2) 5 q11EdgeS002G017082E2AtanP5 q11EdgeS002G017082E2AtanP6 q11EdgeS002G017082E2AtanP5_exact hBridge19
def q11EdgeS002G017082E2AtanSeries : QI := ⟨((-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065 : Rat) / (9009 * 2 ^ 520)), ((-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G017082E2AtanShifted : QI := ⟨((6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G017082E2AtanPositive : QI := ⟨((3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G017082E2AtanValue : QI := ⟨((79742733991 : Rat) / 68719476736), ((637941871929 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5f61921946a797c9 : q11EdgeS002G017082E2AtanSeries.lo = N3.frac (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7571c487684746f : q11EdgeS002G017082E2AtanSeries.hi = N3.frac (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanSeries_exact : atser q11EdgeS002G017082E2AtanRatio = q11EdgeS002G017082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082E2AtanRatio q11EdgeS002G017082E2AtanDown q11EdgeS002G017082E2AtanUp q11EdgeS002G017082E2AtanH0 q11EdgeS002G017082E2AtanP6 q11EdgeS002G017082E2AtanSeries
    q11EdgeS002G017082E2AtanDown_exact q11EdgeS002G017082E2AtanUp_exact q11EdgeS002G017082E2AtanH0_exact q11EdgeS002G017082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E2AtanDown = N3.frac (-58616291285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082E2AtanUp = N3.frac (-14654072821) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G017082E2AtanH0 = N3.frac (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e2fa11ede8b07ec
  have hBridge7 : q11EdgeS002G017082E2AtanP6 = N3.frac (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01464a8a6dec7041
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-58616291285 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58616291284 rfl
  have hBridge11 : q11EdgeS002G017082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-58616291285 : Int) * (1787806747827734188731077600171518704037121910917374429782497102318352458050735699974011347306024153201617539810110841877593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-104794601091959008208214009143592506316665643383388641143541629344160996482397667098225016063585211799311479046674540695633567602677005 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanH0) = N3.frac (-104794601091959008208214009143592506316665643383388641143541629344160996482397667098225016063585211799311479046674540695633567602677005) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G017082E2AtanDown) = N3.frac (58616291285) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-58616291285) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (58616291285 : Int) * (1645205074492709285386725512949339611725096773966400111351473919867369544046636674301440455837191233502710354922242729297119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) = N3.frac (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) / (13 : Rat)) = N3.frac (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-104794601091959008208214009143592506316665643383388641143541629344160996482397667098225016063585211799311479046674540695633567602677005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanH0) - (((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) / (13 : Rat))) = N3.frac (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-104794601091959008208214009143592506316665643383388641143541629344160996482397667098225016063585211799311479046674540695633567602677005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (96435819870024771081052496539379530129267073847628313729834430301026481760575292925416907654435979879243321001107913345953338858223876953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1646955687211700480609611837186974945208189613526349583663358155911162470894910497785549396564589564796812579186771444680271896409736306125154760346168058361815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanH0) + (((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) / (13 : Rat))) = N3.frac (-1646955687211700480609611837186974945208189613526349583663358155911162470894910497785549396564589564796812579186771444680271896409736306125154760346168058361815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-14654072821 : Int) * 1099511627776 - (-58616291285 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G017082E2AtanUp - q11EdgeS002G017082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1646955687211700480609611837186974945208189613526349583663358155911162470894910497785549396564589564796812579186771444680271896409736306125154760346168058361815 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanH0) + (((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G017082E2AtanUp - q11EdgeS002G017082E2AtanDown)) = N3.frac (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G017082E2AtanSeries.lo = N3.frac (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f61921946a797c9
  have hBridge53 : q11EdgeS002G017082E2AtanSeries.hi = N3.frac (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7571c487684746f
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanH0) - (((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) / (13 : Rat))) = q11EdgeS002G017082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G017082E2AtanDown * q11EdgeS002G017082E2AtanH0) + (((-q11EdgeS002G017082E2AtanDown) * q11EdgeS002G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G017082E2AtanUp - q11EdgeS002G017082E2AtanDown)) = q11EdgeS002G017082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_42fbb1141a351398 : q11EdgeS002G017082E2AtanShifted.lo = N3.frac (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d5bfe149ea2bda0 : q11EdgeS002G017082E2AtanShifted.hi = N3.frac (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanShifted_exact : atanS q11EdgeS002G017082E2AtanReduced = q11EdgeS002G017082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082E2AtanReduced q11EdgeS002G017082E2AtanRatio q11EdgeS002G017082E2AtanIndex q11EdgeS002G017082E2AtanSeries q11EdgeS002G017082E2AtanShifted
    q11EdgeS002G017082E2AtanIndex_exact q11EdgeS002G017082E2AtanRatio_exact q11EdgeS002G017082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G017082E2AtanSeries.lo = N3.frac (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f61921946a797c9
  have hBridge9 : q11EdgeS002G017082E2AtanSeries.hi = N3.frac (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7571c487684746f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1646955687211700614269658177041307663546949817106378342827522508724005300445430895008253116721945559424646588235039557311514803945304203616482417844461515393065 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G017082E2AtanSeries.lo) = N3.frac (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1646955687183576647919815063174458135764982978277860462996089430813072325845645523790522128092925727114313580018592563857799144144071215312260052183843690166231 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G017082E2AtanSeries.hi) = N3.frac (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G017082E2AtanShifted.lo = N3.frac (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42fbb1141a351398
  have hBridge21 : q11EdgeS002G017082E2AtanShifted.hi = N3.frac (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d5bfe149ea2bda0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G017082E2AtanSeries.lo) = q11EdgeS002G017082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G017082E2AtanSeries.hi) = q11EdgeS002G017082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G017082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_46c6871ee185bb6e : q11EdgeS002G017082E2AtanPositive.lo = N3.frac (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_112a80301b43a6a4 : q11EdgeS002G017082E2AtanPositive.hi = N3.frac (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E2AtanPositive_exact : atanP q11EdgeS002G017082E2AtanMagnitude = q11EdgeS002G017082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082E2AtanMagnitude q11EdgeS002G017082E2AtanReduced q11EdgeS002G017082E2AtanShifted q11EdgeS002G017082E2AtanPositive
    q11EdgeS002G017082E2AtanReduced_exact q11EdgeS002G017082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E2AtanMagnitude = N3.frac (123228282039351227489) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (123228282039351227489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69612743901851227488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082E2AtanShifted.lo = N3.frac (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42fbb1141a351398
  have hBridge24 : q11EdgeS002G017082E2AtanShifted.hi = N3.frac (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d5bfe149ea2bda0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1210229751652258038325872255101291474239600968248794284418422224506568571417283668731588924050906869854017751760331969090560828568713055845720609074516938039447022618265720281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082E2AtanShifted.hi) = N3.frac (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6051148758247879639422956782686238398399131506846664972402902496157440171054884753403336338213635752507851649561220184666837798469911908452783943249532785114109169091829600963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082E2AtanShifted.lo) = N3.frac (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082E2AtanPositive.lo = N3.frac (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46c6871ee185bb6e
  have hBridge46 : q11EdgeS002G017082E2AtanPositive.hi = N3.frac (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_112a80301b43a6a4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082E2AtanShifted.hi) = q11EdgeS002G017082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082E2AtanShifted.lo) = q11EdgeS002G017082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082E2AtanValue_exact : atanI q11EdgeS002G017082E2AtanArgument = q11EdgeS002G017082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082E2AtanArgument q11EdgeS002G017082E2AtanMagnitude q11EdgeS002G017082E2AtanPositive q11EdgeS002G017082E2AtanValue
    q11EdgeS002G017082E2AtanMagnitude_exact q11EdgeS002G017082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E2AtanArgument = N3.frac (123228282039351227489) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (123228282039351227489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123228282039351227489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082E2AtanPositive.lo = N3.frac (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46c6871ee185bb6e
  have hBridge10 : q11EdgeS002G017082E2AtanPositive.hi = N3.frac (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_112a80301b43a6a4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1275883743856 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 161490230277162525905799522384241370157509013441175226402195632489665763402981817887042372676810493977470348545702304081124524602267571245326563224497631674081172486331826176 rfl
  have hInt13 : (3422044844039841347668721470471788217146285594537591027159134240827954859419656661790132265489070600443317613439238649791485014523233363235700145321206050789249961328163482151 : Int) * 1099511627776 < ((1275883743856 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2787507368376471684789083075487742706074463805839021842443301561028141173777989488607295653499596561199763465184816563891079301819920579356417107280771206725918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G017082E2AtanPositive.lo) = N3.frac (1275883743856) 1099511627776 := root129_rdn_cert (1275883743856 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1275883743858 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 807521325017902559172564754889455863136888511604319552627440256082863524895904557541713711712059504449630534890322987767179848940492596037388366278354670205000089241839992831 rfl
  have hInt17 : (17110224220212617290623736785145500913797673372032061187390679150997181909850954329043214782915775881641183627091043086122822262333083158653624924389636862794419342402948132157 : Int) * 1099511627776 ≤ (1275883743858 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13937466668250268494301848234470464518022975584796665791600045711506171161008951974929976419169975771436538533762271352093839283170448156971329986247989521794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G017082E2AtanPositive.hi) = N3.frac (1275883743858) 1099511627776 := root129_rup_cert (1275883743858 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082E2AtanValue.lo = N3.frac (79742733991) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G017082E2AtanValue.hi = N3.frac (637941871929) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275883743856 : Int) * 68719476736 = (79742733991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082E2AtanPositive.lo) = q11EdgeS002G017082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1275883743858 : Int) * 549755813888 = (637941871929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082E2AtanPositive.hi) = q11EdgeS002G017082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082E2 : EV := ⟨⟨((-144930834429 : Rat) / 274877906944), ((-72465417211 : Rat) / 137438953472)⟩, ⟨((-233503040963 : Rat) / 274877906944), ((-934012163783 : Rat) / 1099511627776)⟩, ⟨((79742733991 : Rat) / 68719476736), ((637941871929 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G017082E2AtU_exact : edge q11EdgeS002G017082E2U q11EdgeS002G017082Y = q11EdgeS002G017082E2 := by
  refine q11Edge082_exact q11EdgeS002G017082E2U q11EdgeS002G017082Y q11EdgeS002G017082E2LogArgument q11EdgeS002G017082E2AtanArgument q11EdgeS002G017082E2LogValue q11EdgeS002G017082E2AtanValue q11EdgeS002G017082E2
    q11EdgeS002G017082E2LogArgument_exact q11EdgeS002G017082E2AtanArgument_exact q11EdgeS002G017082E2LogValue_exact q11EdgeS002G017082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E2U = N3.frac (123228282039351227489) (314254124249208805000) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (314254124249208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314254124249208804999 rfl
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (123228282039351227489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123228282039351227489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082E2LogValue.lo = N3.frac (-233503040963) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G017082E2LogValue.hi = N3.frac (-934012163783) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-233503040963 : Int) * (274877906944 : Int) = (-233503040963 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) = N3.frac (-233503040963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-934012163783 : Int) * (1099511627776 : Int) = (-934012163783 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) = N3.frac (-934012163783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082E2AtanValue.lo = N3.frac (79742733991) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G017082E2AtanValue.hi = N3.frac (637941871929) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-233503040963 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-508380947907 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) - (1 : Rat)) = N3.frac (-508380947907) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86381515922142231766415441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (123228282039351227489 : Int) * (-508380947907 : Int) * (86381515922142231766415441920000 : Int) = (-62646910832116520106161815415523 : Int) * 314254124249208805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) - (1 : Rat))) = N3.frac (-62646910832116520106161815415523) (86381515922142231766415441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134971118628347237135024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (79742733991 : Int) * (134971118628347237135024128 : Int) = (26721559971768613011015625 : Int) * 62850824849841761 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.lo) = N3.frac (26721559971768613011015625) (134971118628347237135024128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86381515922142231766415441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134971118628347237135024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86381515922142231766415441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-62646910832116520106161815415523 : Int) * 134971118628347237135024128 + (26721559971768613011015625 : Int) * 86381515922142231766415441920000) * (86381515922142231766415441920000 : Int) = (-45545112450184607779111815415523 : Int) * 86381515922142231766415441920000 * 134971118628347237135024128 := rfl
  have hBridge57 : ((q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.lo)) = N3.frac (-45545112450184607779111815415523) (86381515922142231766415441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-934012163783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2033523791559 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2033523791559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (123228282039351227489 : Int) * (-2033523791559 : Int) * (345526063688568927065661767680000 : Int) = (-250587643319963328963932026965351 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) - (1 : Rat))) = N3.frac (-250587643319963328963932026965351) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (637941871929 : Int) * (1079768949026777897080193024 : Int) = (213772479774484001201484375 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.hi) = N3.frac (213772479774484001201484375) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-250587643319963328963932026965351 : Int) * 1079768949026777897080193024 + (213772479774484001201484375 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (-182180449792128448579457026965351 : Int) * 345526063688568927065661767680000 * 1079768949026777897080193024 := rfl
  have hBridge77 : ((q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.hi)) = N3.frac (-182180449792128448579457026965351) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86381515922142231766415441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-579723337716 : Int) * 86381515922142231766415441920000 ≤ (-45545112450184607779111815415523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8650377596258043909399906353152 rfl
  have hInt80 : (-45545112450184607779111815415523 : Int) * 1099511627776 < ((-579723337716 : Int)+1) * 86381515922142231766415441920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77731138325884187857015535566847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.lo))) = N3.frac (-579723337716) 1099511627776 := root129_rdn_cert (-579723337716 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-579723337688 : Int)-1) * 345526063688568927065661767680000 < (-182180449792128448579457026965351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172173705162738228094702530330623 rfl
  have hInt84 : (-182180449792128448579457026965351 : Int) * 1099511627776 ≤ (-579723337688 : Int) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173352358525830698970959237349376 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.hi))) = N3.frac (-579723337688) 1099511627776 := root129_rup_cert (-579723337688 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082E2.g.lo = N3.frac (-144930834429) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-579723337716 : Int) * 274877906944 = (-144930834429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.lo))) = q11EdgeS002G017082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082E2.g.hi = N3.frac (-72465417211) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-579723337688 : Int) * 137438953472 = (-72465417211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E2AtanValue.hi))) = q11EdgeS002G017082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082E2.l.lo = N3.frac (-233503040963) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-233503040963 : Int) * 274877906944 = (-233503040963 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.lo) = q11EdgeS002G017082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082E2.l.hi = N3.frac (-934012163783) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-934012163783 : Int) * 1099511627776 = (-934012163783 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E2LogValue.hi) = q11EdgeS002G017082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082E2.a.lo = N3.frac (79742733991) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (79742733991 : Int) * 68719476736 = (79742733991 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G017082E2AtanValue.lo = q11EdgeS002G017082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082E2.a.hi = N3.frac (637941871929) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (637941871929 : Int) * 549755813888 = (637941871929 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G017082E2AtanValue.hi = q11EdgeS002G017082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082E2_exact : edge (q11EdgeS002G017082X - 2) q11EdgeS002G017082Y = q11EdgeS002G017082E2 := by
  rw [q11EdgeS002G017082E2U_exact]
  exact q11EdgeS002G017082E2AtU_exact

end Li2Lean.P0.Q11Data
end
