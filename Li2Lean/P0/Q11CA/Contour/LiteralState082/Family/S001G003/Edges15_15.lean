/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082E2U : Rat := ((126251469274232333561 : Rat) / 312848121442548445000)
def q11EdgeS001G003082E2LogArgument : Rat := ((16509928386673774876608124988311566940721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082E2AtanArgument : Rat := ((126251469274232333561 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082E2U_exact : q11EdgeS001G003082X - 2 = q11EdgeS001G003082E2U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 1 - (2 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (126251469274232333561 : Int) * 312848121442548445000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082X - (2 : Rat)) = N3.frac (126251469274232333561) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082E2U = N3.frac (126251469274232333561) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126251469274232333561 : Int) * 312848121442548445000 = (126251469274232333561 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X - (2 : Rat)) = q11EdgeS001G003082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082E2LogArgument_exact : q11EdgeS001G003082E2U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082E2LogArgument := by
  have hBridge1 : q11EdgeS001G003082E2U = N3.frac (126251469274232333561) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126251469274232333561 : Int) * (126251469274232333561 : Int) * (97873947090131540135292816171918025000000 : Int) = (15939433493902430993951874988311566940721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082E2U * q11EdgeS001G003082E2U) = N3.frac (15939433493902430993951874988311566940721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2U ^ 2) = (q11EdgeS001G003082E2U * q11EdgeS001G003082E2U) := pow_two q11EdgeS001G003082E2U
  have hBridge8 : (q11EdgeS001G003082E2U ^ 2) = N3.frac (15939433493902430993951874988311566940721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15939433493902430993951874988311566940721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (16509928386673774876608124988311566940721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082E2U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (16509928386673774876608124988311566940721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082E2LogArgument = N3.frac (16509928386673774876608124988311566940721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16509928386673774876608124988311566940721 : Int) * 97873947090131540135292816171918025000000 = (16509928386673774876608124988311566940721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082E2U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082E2AtanArgument_exact : q11EdgeS001G003082E2U / q11EdgeS001G003082Y = q11EdgeS001G003082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G003082E2U = N3.frac (126251469274232333561) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126251469274232333561 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (126251469274232333561 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082E2U / q11EdgeS001G003082Y) = N3.frac (126251469274232333561) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082E2AtanArgument = N3.frac (126251469274232333561) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126251469274232333561 : Int) * 23885034912500000000 = (126251469274232333561 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082E2U / q11EdgeS001G003082Y) = q11EdgeS001G003082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082E2LogK : Int := -2
def q11EdgeS001G003082E2LogDown : Rat := ((370943622375 : Rat) / 549755813888)
def q11EdgeS001G003082E2LogUp : Rat := ((741887244751 : Rat) / 1099511627776)
def q11EdgeS001G003082E2LogY : Rat := ((-178812191513 : Rat) / 920699436263)
theorem q11EdgeS001G003082E2LogK_exact : logRed q11EdgeS001G003082E2LogArgument = q11EdgeS001G003082E2LogK := by
  have hBridge1 : q11EdgeS001G003082E2LogArgument = N3.frac (16509928386673774876608124988311566940721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-45738239871704167835327859132160629710319 : Int) * 16509928386673774876608124988311566940721 + (7715383789712123206425833334991121685331 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082E2LogArgument.num = (16509928386673774876608124988311566940721 : Int) ∧ q11EdgeS001G003082E2LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (-45738239871704167835327859132160629710319) (7715383789712123206425833334991121685331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16509928386673774876608124988311566940721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16509928386673774876608124988311566940721 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16509928386673774876608124988311566940721 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12234243386266442516911602021489753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16509928386673774876608124988311566940721 : Int) * 8 * (12234243386266442516911602021489753125000 : Int) = (16509928386673774876608124988311566940721 : Int) * 97873947090131540135292816171918025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G003082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16509928386673774876608124988311566940721) (12234243386266442516911602021489753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (12234243386266442516911602021489753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12234243386266442516911602021489753124999 rfl
  have hInt42 : (4 : Int) * 12234243386266442516911602021489753125000 < (16509928386673774876608124988311566940721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592811614955554562177966878975688322162 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G003082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16509928386673774876608124988311566940721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G003082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G003082E2LogDown_exact : rdn (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK) = q11EdgeS001G003082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G003082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G003082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G003082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G003082E2LogArgument = N3.frac (16509928386673774876608124988311566940721) (97873947090131540135292816171918025000000) := rfl
  have hInt11 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16509928386673774876608124988311566940721 : Int) * 4 * (24468486772532885033823204042979506250000 : Int) = (16509928386673774876608124988311566940721 : Int) * 97873947090131540135292816171918025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK) = N3.frac (16509928386673774876608124988311566940721) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24468486772532885033823204042979506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (741887244750 : Int) * 24468486772532885033823204042979506250000 ≤ (16509928386673774876608124988311566940721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20629704358365645502585468313430521566496 rfl
  have hInt19 : (16509928386673774876608124988311566940721 : Int) * 1099511627776 < ((741887244750 : Int)+1) * 24468486772532885033823204042979506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3838782414167239531237735729548984683503 rfl
  have hBridge20 : (rdn (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK)) = N3.frac (741887244750) 1099511627776 := root129_rdn_cert (741887244750 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G003082E2LogDown = N3.frac (370943622375) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (741887244750 : Int) * 549755813888 = (370943622375 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK)) = q11EdgeS001G003082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G003082E2LogUp_exact : rup (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK) = q11EdgeS001G003082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G003082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G003082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G003082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G003082E2LogArgument = N3.frac (16509928386673774876608124988311566940721) (97873947090131540135292816171918025000000) := rfl
  have hInt18 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24468486772532885033823204042979506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16509928386673774876608124988311566940721 : Int) * 4 * (24468486772532885033823204042979506250000 : Int) = (16509928386673774876608124988311566940721 : Int) * 97873947090131540135292816171918025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK) = N3.frac (16509928386673774876608124988311566940721) (24468486772532885033823204042979506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24468486772532885033823204042979506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((741887244751 : Int)-1) * 24468486772532885033823204042979506250000 < (16509928386673774876608124988311566940721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20629704358365645502585468313430521566495 rfl
  have hInt26 : (16509928386673774876608124988311566940721 : Int) * 1099511627776 ≤ (741887244751 : Int) * 24468486772532885033823204042979506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3838782414167239531237735729548984683504 rfl
  have hBridge27 : (rup (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK)) = N3.frac (741887244751) 1099511627776 := root129_rup_cert (741887244751 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G003082E2LogUp = N3.frac (741887244751) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (741887244751 : Int) * 1099511627776 = (741887244751 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G003082E2LogArgument / pow2z q11EdgeS001G003082E2LogK)) = q11EdgeS001G003082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G003082E2LogY_exact : logCoordinate q11EdgeS001G003082E2LogDown = q11EdgeS001G003082E2LogY := by
  have hBridge1 : q11EdgeS001G003082E2LogDown = N3.frac (370943622375) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((370943622375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178812191513 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082E2LogDown - (1 : Rat)) = N3.frac (-178812191513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((370943622375 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (920699436263 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082E2LogDown + (1 : Rat)) = N3.frac (920699436263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-178812191513 : Int) * 549755813888 * (920699436263 : Int) = (-178812191513 : Int) * 549755813888 * (920699436263 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082E2LogDown - (1 : Rat)) / (q11EdgeS001G003082E2LogDown + (1 : Rat))) = N3.frac (-178812191513) (920699436263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082E2LogDown = ((q11EdgeS001G003082E2LogDown - (1 : Rat)) / (q11EdgeS001G003082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082E2LogDown = N3.frac (-178812191513) (920699436263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt23 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-178812191513 : Int) * 920699436263 = (-178812191513 : Int) * 920699436263 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082E2LogDown = q11EdgeS001G003082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082E2LogH0 : Rat := ((1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292 : Rat) / 1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785)
def q11EdgeS001G003082E2LogH1 : Rat := ((610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003 : Rat) / 1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265)
def q11EdgeS001G003082E2LogH2 : Rat := ((433841275556617782660206352212086365592534585486454815408176365046591575392 : Rat) / 2110622202585004942024105658381996512347664007780620190640774241250100868185)
def q11EdgeS001G003082E2LogH3 : Rat := ((73290225750860331426055657935158071490597056504079 : Rat) / 497971793204467732794234362720323146420603975562773)
def q11EdgeS001G003082E2LogH4 : Rat := ((9612326169788202096519380 : Rat) / 83921057741565593941111731)
def q11EdgeS001G003082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082E2LogP1 : Rat := ((31973799833681789229169 : Rat) / 847687451935005999405169)
def q11EdgeS001G003082E2LogP2 : Rat := ((1022323875804349612572954778410564859200430561 : Rat) / 718574016168063106485186670592096892381823918561)
def q11EdgeS001G003082E2LogP3 : Rat := ((32687578970162035790404468206473769329687629403190036882857100233809 : Rat) / 609126176792209218477375370384414577878113710759197746216673662698441809)
def q11EdgeS001G003082E2LogP4 : Rat := ((1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721 : Rat) / 516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721)
def q11EdgeS001G003082E2LogP5 : Rat := ((33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849 : Rat) / 437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849)
def q11EdgeS001G003082E2LogP6 : Rat := ((1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481 : Rat) / 371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481)
theorem q11EdgeS001G003082E2LogH6_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 6 0 = q11EdgeS001G003082E2LogH6 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082E2LogH5_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 5 1 = q11EdgeS001G003082E2LogH5 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31973799833681789229169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 847687451935005999405169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH6)) = q11EdgeS001G003082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 5 0 q11EdgeS001G003082E2LogH6 q11EdgeS001G003082E2LogH5 q11EdgeS001G003082E2LogH6_exact hBridge32
theorem q11EdgeS001G003082E2LogH4_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 4 2 = q11EdgeS001G003082E2LogH4 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH4 = N3.frac (9612326169788202096519380) (83921057741565593941111731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9324561971285065993456859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31973799833681789229169 : Int) * (1 : Int) * (9324561971285065993456859 : Int) = (31973799833681789229169 : Int) * 847687451935005999405169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH5) = N3.frac (31973799833681789229169) (9324561971285065993456859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9324561971285065993456859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83921057741565593941111731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9324561971285065993456859 + (31973799833681789229169 : Int) * 9) * (83921057741565593941111731 : Int) = (9612326169788202096519380 : Int) * 9 * 9324561971285065993456859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH5)) = N3.frac (9612326169788202096519380) (83921057741565593941111731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83921057741565593941111731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83921057741565593941111731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9612326169788202096519380 : Int) * 83921057741565593941111731 = (9612326169788202096519380 : Int) * 83921057741565593941111731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH5)) = q11EdgeS001G003082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 4 1 q11EdgeS001G003082E2LogH5 q11EdgeS001G003082E2LogH4 q11EdgeS001G003082E2LogH5_exact hBridge32
theorem q11EdgeS001G003082E2LogH3_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 3 3 = q11EdgeS001G003082E2LogH3 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH3 = N3.frac (73290225750860331426055657935158071490597056504079) (497971793204467732794234362720323146420603975562773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E2LogH4 = N3.frac (9612326169788202096519380) (83921057741565593941111731) := rfl
  have hInt19 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83921057741565593941111731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71138827600638247542033480388617592345800567937539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31973799833681789229169 : Int) * (9612326169788202096519380 : Int) * (71138827600638247542033480388617592345800567937539 : Int) = (307342592888869126288882506648639877828069795220 : Int) * 847687451935005999405169 * 83921057741565593941111731 := rfl
  have hBridge23 : ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH4) = N3.frac (307342592888869126288882506648639877828069795220) (71138827600638247542033480388617592345800567937539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71138827600638247542033480388617592345800567937539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497971793204467732794234362720323146420603975562773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71138827600638247542033480388617592345800567937539 + (307342592888869126288882506648639877828069795220 : Int) * 7) * (497971793204467732794234362720323146420603975562773 : Int) = (73290225750860331426055657935158071490597056504079 : Int) * 7 * 71138827600638247542033480388617592345800567937539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH4)) = N3.frac (73290225750860331426055657935158071490597056504079) (497971793204467732794234362720323146420603975562773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497971793204467732794234362720323146420603975562773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497971793204467732794234362720323146420603975562773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73290225750860331426055657935158071490597056504079 : Int) * 497971793204467732794234362720323146420603975562773 = (73290225750860331426055657935158071490597056504079 : Int) * 497971793204467732794234362720323146420603975562773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH4)) = q11EdgeS001G003082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 3 2 q11EdgeS001G003082E2LogH4 q11EdgeS001G003082E2LogH3 q11EdgeS001G003082E2LogH4_exact hBridge32
theorem q11EdgeS001G003082E2LogH2_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 2 4 = q11EdgeS001G003082E2LogH2 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH2 = N3.frac (433841275556617782660206352212086365592534585486454815408176365046591575392) (2110622202585004942024105658381996512347664007780620190640774241250100868185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E2LogH3 = N3.frac (73290225750860331426055657935158071490597056504079) (497971793204467732794234362720323146420603975562773) := rfl
  have hInt19 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497971793204467732794234362720323146420603975562773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422124440517000988404821131676399302469532801556124038128154848250020173637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31973799833681789229169 : Int) * (73290225750860331426055657935158071490597056504079 : Int) * (422124440517000988404821131676399302469532801556124038128154848250020173637 : Int) = (2343367007923358851077044107137412624600356786066155456004303359314280351 : Int) * 847687451935005999405169 * 497971793204467732794234362720323146420603975562773 := rfl
  have hBridge23 : ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH3) = N3.frac (2343367007923358851077044107137412624600356786066155456004303359314280351) (422124440517000988404821131676399302469532801556124038128154848250020173637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422124440517000988404821131676399302469532801556124038128154848250020173637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2110622202585004942024105658381996512347664007780620190640774241250100868185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422124440517000988404821131676399302469532801556124038128154848250020173637 + (2343367007923358851077044107137412624600356786066155456004303359314280351 : Int) * 5) * (2110622202585004942024105658381996512347664007780620190640774241250100868185 : Int) = (433841275556617782660206352212086365592534585486454815408176365046591575392 : Int) * 5 * 422124440517000988404821131676399302469532801556124038128154848250020173637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH3)) = N3.frac (433841275556617782660206352212086365592534585486454815408176365046591575392) (2110622202585004942024105658381996512347664007780620190640774241250100868185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2110622202585004942024105658381996512347664007780620190640774241250100868185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2110622202585004942024105658381996512347664007780620190640774241250100868185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (433841275556617782660206352212086365592534585486454815408176365046591575392 : Int) * 2110622202585004942024105658381996512347664007780620190640774241250100868185 = (433841275556617782660206352212086365592534585486454815408176365046591575392 : Int) * 2110622202585004942024105658381996512347664007780620190640774241250100868185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH3)) = q11EdgeS001G003082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 2 3 q11EdgeS001G003082E2LogH3 q11EdgeS001G003082E2LogH2 q11EdgeS001G003082E2LogH3_exact hBridge32
theorem q11EdgeS001G003082E2LogH1_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 1 5 = q11EdgeS001G003082E2LogH1 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH1 = N3.frac (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003) (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E2LogH2 = N3.frac (433841275556617782660206352212086365592534585486454815408176365046591575392) (2110622202585004942024105658381996512347664007780620190640774241250100868185) := rfl
  have hInt19 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2110622202585004942024105658381996512347664007780620190640774241250100868185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31973799833681789229169 : Int) * (433841275556617782660206352212086365592534585486454815408176365046591575392 : Int) * (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) = (13871554104236480950109178319561006279889314956676122079639778251048945498513056534493281029009248 : Int) * 847687451935005999405169 * 2110622202585004942024105658381996512347664007780620190640774241250100868185 := rfl
  have hBridge23 : ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH2) = N3.frac (13871554104236480950109178319561006279889314956676122079639778251048945498513056534493281029009248) (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 + (13871554104236480950109178319561006279889314956676122079639778251048945498513056534493281029009248 : Int) * 3) * (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) = (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003 : Int) * 3 * 1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH2)) = N3.frac (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003) (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003 : Int) * 1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 = (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003 : Int) * 1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH2)) = q11EdgeS001G003082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 1 4 q11EdgeS001G003082E2LogH2 q11EdgeS001G003082E2LogH1 q11EdgeS001G003082E2LogH2_exact hBridge32
theorem q11EdgeS001G003082E2LogH0_exact : hsum (q11EdgeS001G003082E2LogY ^ 2) 0 6 = q11EdgeS001G003082E2LogH0 := by
  have hBridge1 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt2 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge6 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge8 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082E2LogH0 = N3.frac (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292) (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082E2LogH1 = N3.frac (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003) (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265) := rfl
  have hInt19 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31973799833681789229169 : Int) * (610254206406480771623958685501181429078175170524381676221661513514339188845139415233208401187892003 : Int) * (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) = (19512145843303147170850855704048093418882611594227248253357394284338820339081449289436412759179806899360063291661389435507 : Int) * 847687451935005999405169 * 1789147956906732872021548521544861268394857566703116662426065205789870730039879076096145360476648265 := rfl
  have hBridge23 : ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH1) = N3.frac (19512145843303147170850855704048093418882611594227248253357394284338820339081449289436412759179806899360063291661389435507) (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 + (19512145843303147170850855704048093418882611594227248253357394284338820339081449289436412759179806899360063291661389435507 : Int) * 1) * (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) = (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292 : Int) * 1 * 1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH1)) = N3.frac (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292) (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292 : Int) * 1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 = (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292 : Int) * 1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082E2LogY ^ 2) * q11EdgeS001G003082E2LogH1)) = q11EdgeS001G003082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 0 5 q11EdgeS001G003082E2LogH1 q11EdgeS001G003082E2LogH0 q11EdgeS001G003082E2LogH1_exact hBridge32
theorem q11EdgeS001G003082E2LogP0_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082E2LogP0 := by
  have hBridge1 : q11EdgeS001G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082E2LogP1_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082E2LogP1 := by
  have hBridge1 : q11EdgeS001G003082E2LogP1 = N3.frac (31973799833681789229169) (847687451935005999405169) := rfl
  have hBridge2 : q11EdgeS001G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt4 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge8 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge10 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31973799833681789229169 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 1 * 847687451935005999405169 := rfl
  have hBridge15 : (q11EdgeS001G003082E2LogP0 * (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31973799833681789229169 : Int) * 847687451935005999405169 = (31973799833681789229169 : Int) * 847687451935005999405169 := rfl
  have hBridge19 : (q11EdgeS001G003082E2LogP0 * (q11EdgeS001G003082E2LogY ^ 2)) = q11EdgeS001G003082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 0 q11EdgeS001G003082E2LogP0 q11EdgeS001G003082E2LogP1 q11EdgeS001G003082E2LogP0_exact hBridge19
theorem q11EdgeS001G003082E2LogP2_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082E2LogP2 := by
  have hBridge1 : q11EdgeS001G003082E2LogP2 = N3.frac (1022323875804349612572954778410564859200430561) (718574016168063106485186670592096892381823918561) := rfl
  have hBridge2 : q11EdgeS001G003082E2LogP1 = N3.frac (31973799833681789229169) (847687451935005999405169) := rfl
  have hBridge3 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt4 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge8 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge10 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge9.trans hBridge8
  have hInt11 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718574016168063106485186670592096892381823918561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31973799833681789229169 : Int) * (31973799833681789229169 : Int) * (718574016168063106485186670592096892381823918561 : Int) = (1022323875804349612572954778410564859200430561 : Int) * 847687451935005999405169 * 847687451935005999405169 := rfl
  have hBridge15 : (q11EdgeS001G003082E2LogP1 * (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (1022323875804349612572954778410564859200430561) (718574016168063106485186670592096892381823918561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718574016168063106485186670592096892381823918561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718574016168063106485186670592096892381823918561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1022323875804349612572954778410564859200430561 : Int) * 718574016168063106485186670592096892381823918561 = (1022323875804349612572954778410564859200430561 : Int) * 718574016168063106485186670592096892381823918561 := rfl
  have hBridge19 : (q11EdgeS001G003082E2LogP1 * (q11EdgeS001G003082E2LogY ^ 2)) = q11EdgeS001G003082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 1 q11EdgeS001G003082E2LogP1 q11EdgeS001G003082E2LogP2 q11EdgeS001G003082E2LogP1_exact hBridge19
theorem q11EdgeS001G003082E2LogP3_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082E2LogP3 := by
  have hBridge1 : q11EdgeS001G003082E2LogP3 = N3.frac (32687578970162035790404468206473769329687629403190036882857100233809) (609126176792209218477375370384414577878113710759197746216673662698441809) := rfl
  have hBridge2 : q11EdgeS001G003082E2LogP2 = N3.frac (1022323875804349612572954778410564859200430561) (718574016168063106485186670592096892381823918561) := rfl
  have hBridge3 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt4 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge8 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge10 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge9.trans hBridge8
  have hInt11 : (718574016168063106485186670592096892381823918561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609126176792209218477375370384414577878113710759197746216673662698441809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1022323875804349612572954778410564859200430561 : Int) * (31973799833681789229169 : Int) * (609126176792209218477375370384414577878113710759197746216673662698441809 : Int) = (32687578970162035790404468206473769329687629403190036882857100233809 : Int) * 718574016168063106485186670592096892381823918561 * 847687451935005999405169 := rfl
  have hBridge15 : (q11EdgeS001G003082E2LogP2 * (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (32687578970162035790404468206473769329687629403190036882857100233809) (609126176792209218477375370384414577878113710759197746216673662698441809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609126176792209218477375370384414577878113710759197746216673662698441809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609126176792209218477375370384414577878113710759197746216673662698441809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32687578970162035790404468206473769329687629403190036882857100233809 : Int) * 609126176792209218477375370384414577878113710759197746216673662698441809 = (32687578970162035790404468206473769329687629403190036882857100233809 : Int) * 609126176792209218477375370384414577878113710759197746216673662698441809 := rfl
  have hBridge19 : (q11EdgeS001G003082E2LogP2 * (q11EdgeS001G003082E2LogY ^ 2)) = q11EdgeS001G003082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 2 q11EdgeS001G003082E2LogP2 q11EdgeS001G003082E2LogP3 q11EdgeS001G003082E2LogP2_exact hBridge19
theorem q11EdgeS001G003082E2LogP4_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082E2LogP4 := by
  have hBridge1 : q11EdgeS001G003082E2LogP4 = N3.frac (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721) (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721) := rfl
  have hBridge2 : q11EdgeS001G003082E2LogP3 = N3.frac (32687578970162035790404468206473769329687629403190036882857100233809) (609126176792209218477375370384414577878113710759197746216673662698441809) := rfl
  have hBridge3 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt4 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge8 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge10 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge9.trans hBridge8
  have hInt11 : (609126176792209218477375370384414577878113710759197746216673662698441809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32687578970162035790404468206473769329687629403190036882857100233809 : Int) * (31973799833681789229169 : Int) * (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 : Int) = (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721 : Int) * 609126176792209218477375370384414577878113710759197746216673662698441809 * 847687451935005999405169 := rfl
  have hBridge15 : (q11EdgeS001G003082E2LogP3 * (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721) (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721 : Int) * 516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 = (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721 : Int) * 516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 := rfl
  have hBridge19 : (q11EdgeS001G003082E2LogP3 * (q11EdgeS001G003082E2LogY ^ 2)) = q11EdgeS001G003082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 3 q11EdgeS001G003082E2LogP3 q11EdgeS001G003082E2LogP4 q11EdgeS001G003082E2LogP3_exact hBridge19
theorem q11EdgeS001G003082E2LogP5_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082E2LogP5 := by
  have hBridge1 : q11EdgeS001G003082E2LogP5 = N3.frac (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849) (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849) := rfl
  have hBridge2 : q11EdgeS001G003082E2LogP4 = N3.frac (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721) (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721) := rfl
  have hBridge3 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt4 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge8 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge10 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge9.trans hBridge8
  have hInt11 : (516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1045146107039627251207641997775172467337671966080789133630716066774610287072684207782774721 : Int) * (31973799833681789229169 : Int) * (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 : Int) = (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849 : Int) * 516348616711899818765237668555515517574273468023987492763655182046138738828247929609277160310721 * 847687451935005999405169 := rfl
  have hBridge15 : (q11EdgeS001G003082E2LogP4 * (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849) (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849 : Int) * 437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 = (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849 : Int) * 437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 := rfl
  have hBridge19 : (q11EdgeS001G003082E2LogP4 * (q11EdgeS001G003082E2LogY ^ 2)) = q11EdgeS001G003082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 4 q11EdgeS001G003082E2LogP4 q11EdgeS001G003082E2LogP5 q11EdgeS001G003082E2LogP4_exact hBridge19
theorem q11EdgeS001G003082E2LogP6_exact : (q11EdgeS001G003082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082E2LogP6 := by
  have hBridge1 : q11EdgeS001G003082E2LogP6 = N3.frac (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481) (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481) := rfl
  have hBridge2 : q11EdgeS001G003082E2LogP5 = N3.frac (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849) (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849) := rfl
  have hBridge3 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hInt4 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge8 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge10 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge9.trans hBridge8
  have hInt11 : (437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33417292423436803287732681384925540369732699913154900464779205996905768486912437461350282846086399000626569036849 : Int) * (31973799833681789229169 : Int) * (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 : Int) = (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481 : Int) * 437702243210675413146652724584061531512954833686689252005717595112429984745806436291673613492619708798241056781213516849 * 847687451935005999405169 := rfl
  have hBridge15 : (q11EdgeS001G003082E2LogP5 * (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481) (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481 : Int) * 371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 = (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481 : Int) * 371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 := rfl
  have hBridge19 : (q11EdgeS001G003082E2LogP5 * (q11EdgeS001G003082E2LogY ^ 2)) = q11EdgeS001G003082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2LogY ^ 2) 5 q11EdgeS001G003082E2LogP5 q11EdgeS001G003082E2LogP6 q11EdgeS001G003082E2LogP5_exact hBridge19
def q11EdgeS001G003082E2LogPositive : QI := ⟨((-1956821159935 : Rat) / 1099511627776), ((-1956821157377 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082E2LogPositive_exact : logPos q11EdgeS001G003082E2LogArgument q11EdgeS001G003082E2LogK = q11EdgeS001G003082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082E2LogArgument q11EdgeS001G003082E2LogK q11EdgeS001G003082E2LogDown q11EdgeS001G003082E2LogUp q11EdgeS001G003082E2LogY q11EdgeS001G003082E2LogH0 q11EdgeS001G003082E2LogP6 q11EdgeS001G003082E2LogPositive
    q11EdgeS001G003082E2LogDown_exact q11EdgeS001G003082E2LogUp_exact q11EdgeS001G003082E2LogY_exact q11EdgeS001G003082E2LogH0_exact q11EdgeS001G003082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E2LogDown = N3.frac (370943622375) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G003082E2LogUp = N3.frac (741887244751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082E2LogY = N3.frac (-178812191513) (920699436263) := rfl
  have hBridge7 : q11EdgeS001G003082E2LogH0 = N3.frac (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292) (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785) := rfl
  have hBridge8 : q11EdgeS001G003082E2LogP6 = N3.frac (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481) (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (370943622375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370943622374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (920699436263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920699436262 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-178812191513 : Int) * 1 < (0 : Int) * 920699436263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178812191512 rfl
  have hBridge16 : q11EdgeS001G003082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082E2LogY) = N3.frac (178812191513) (920699436263) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178812191513) (920699436263))
  have hInt18 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-178812191513 : Int) * (1536150418568293453724002546387821300111271110318605506453168861348908717483300751040085483511107097885265325038566225317292 : Int) * (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) = (-274682422837808800316880546369598768686317257988154638267000387801249209104179185274356499417479286049713700601614297992369126294542796 : Int) * 920699436263 * 1516638272724990306553151690683773206692388498724378258199811467064569897144219301750649070751927290985905261746904835881785 := rfl
  have hBridge22 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0) = N3.frac (-274682422837808800316880546369598768686317257988154638267000387801249209104179185274356499417479286049713700601614297992369126294542796) (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-274682422837808800316880546369598768686317257988154638267000387801249209104179185274356499417479286049713700601614297992369126294542796 : Int) * (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) = (-549364845675617600633761092739197537372634515976309276534000775602498418208358370548712998834958572099427401203228595984738252589085592 : Int) * 1 * 1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) = N3.frac (-549364845675617600633761092739197537372634515976309276534000775602498418208358370548712998834958572099427401203228595984738252589085592) (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341611438436703415226070871018317780047613421037737045498196799903801966868028260193083841626367843623918492033661279686793552540136102275807828007208338503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178812191513 : Int) * (1068477818930579376289651101077303201146352018283012119716252071916514993653987801683166219820272997641338529408777687497871442466648481 : Int) * (341611438436703415226070871018317780047613421037737045498196799903801966868028260193083841626367843623918492033661279686793552540136102275807828007208338503 : Int) = (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * 920699436263 * 371034699253493720313739849598218065600381305962738487036497519710876763461021248418398350460517798615011110963592854317083161387690076559192481 := rfl
  have hBridge32 : ((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) = N3.frac (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753) (341611438436703415226070871018317780047613421037737045498196799903801966868028260193083841626367843623918492033661279686793552540136102275807828007208338503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (920699436263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-178812191513 : Int) * (-178812191513 : Int) * (847687451935005999405169 : Int) = (31973799833681789229169 : Int) * 920699436263 * 920699436263 := rfl
  have hBridge37 : (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) = N3.frac (31973799833681789229169) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082E2LogY ^ 2) = (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogY) := pow_two q11EdgeS001G003082E2LogY
  have hBridge39 : (q11EdgeS001G003082E2LogY ^ 2) = N3.frac (31973799833681789229169) (847687451935005999405169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 847687451935005999405169 - (31973799833681789229169 : Int) * 1) * (847687451935005999405169 : Int) = (815713652101324210176000 : Int) * 1 * 847687451935005999405169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2)) = N3.frac (815713652101324210176000) (847687451935005999405169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (341611438436703415226070871018317780047613421037737045498196799903801966868028260193083841626367843623918492033661279686793552540136102275807828007208338503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (847687451935005999405169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328726246225189206533534256661301157419864955485802529545418186078770023245784703638602771498080974671748545333828059746031420513401595904692951567040512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (815713652101324210176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * 847687451935005999405169 * (328726246225189206533534256661301157419864955485802529545418186078770023245784703638602771498080974671748545333828059746031420513401595904692951567040512000 : Int) = (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * 341611438436703415226070871018317780047613421037737045498196799903801966868028260193083841626367843623918492033661279686793552540136102275807828007208338503 * (815713652101324210176000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))) = N3.frac (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753) (328726246225189206533534256661301157419864955485802529545418186078770023245784703638602771498080974671748545333828059746031420513401595904692951567040512000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (328726246225189206533534256661301157419864955485802529545418186078770023245784703638602771498080974671748545333828059746031420513401595904692951567040512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * (164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 : Int) = (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * 1 * 328726246225189206533534256661301157419864955485802529545418186078770023245784703638602771498080974671748545333828059746031420513401595904692951567040512000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2)))) = N3.frac (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753) (164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G003082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G003082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G003082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G003082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((741887244751 : Int) * 549755813888 - (370943622375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G003082E2LogUp - q11EdgeS001G003082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (741887244750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (370943622375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (741887244750 : Int) = (1 : Int) * 1099511627776 * (370943622375 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082E2LogUp - q11EdgeS001G003082E2LogDown) / q11EdgeS001G003082E2LogDown) = N3.frac (1) (741887244750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-549364845675617600633761092739197537372634515976309276534000775602498418208358370548712998834958572099427401203228595984738252589085592 : Int) * 164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 - (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * 1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455) * (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) = (-14937480197538748064333847373171103731967115494059792184532600902176991564798067903745519966018140888464005202690546235534272859241310174849028004507719951343 : Int) * 1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 * 164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) = N3.frac (-14937480197538748064333847373171103731967115494059792184532600902176991564798067903745519966018140888464005202690546235534272859241310174849028004507719951343) (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14937480197538748064333847373171103731967115494059792184532600902176991564798067903745519966018140888464005202690546235534272859241310174849028004507719951343 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000) * (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 : Int) = (-257767258224891559019924703935589569649115493430014583229021754233596367753359592624977636324398816258425475840041886940244239521505027811586599551712840481779885344734359 : Int) * 37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogK : Rat) * L2.hi)) = N3.frac (-257767258224891559019924703935589569649115493430014583229021754233596367753359592624977636324398816258425475840041886940244239521505027811586599551712840481779885344734359) (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-549364845675617600633761092739197537372634515976309276534000775602498418208358370548712998834958572099427401203228595984738252589085592 : Int) * 164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 + (191056860386007296285153184045786060620949458234536040585202548702118927992792846450736181846714911694185622406308138520110654150199909299822541753 : Int) * 1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455) * (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) = (-14937480109270478565998476489430332702813955487181142480176950151813414064419123171075224905778024875281715999976788683819912862950187957456669907989705661457 : Int) * 1396368002712788624075626316258475340403425869628519956939740274939232495721242604731066088435644258331487735969100740981467984010169455 * 164363123112594603266767128330650578709932477742901264772709093039385011622892351819301385749040487335874272666914029873015710256700797952346475783520256000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) = N3.frac (-14937480109270478565998476489430332702813955487181142480176950151813414064419123171075224905778024875281715999976788683819912862950187957456669907989705661457) (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741887244750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14937480109270478565998476489430332702813955487181142480176950151813414064419123171075224905778024875281715999976788683819912862950187957456669907989705661457 : Int) * 741887244750 + (1 : Int) * 37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000) * (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) = (-14937480109219301137477241149301345795003420193998378264228876740537130222511086461046738958729049654161325720380211272807540634265005903625034889402884168721 : Int) * 37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 * 741887244750 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogUp - q11EdgeS001G003082E2LogDown) / q11EdgeS001G003082E2LogDown)) = N3.frac (-14937480109219301137477241149301345795003420193998378264228876740537130222511086461046738958729049654161325720380211272807540634265005903625034889402884168721) (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14937480109219301137477241149301345795003420193998378264228876740537130222511086461046738958729049654161325720380211272807540634265005903625034889402884168721 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000) * (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 : Int) = (-257767257887979606326242826849912321099948082719297670052799094297236650473498245259853975730759947923299755920736498802900237221439344244442867964327923980635536926262121 : Int) * 37967881439009353354623206644380283681994402358610192162495800492097937684888133270258620108028352574586956986057140900666629069297884326992035905993179136000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogUp - q11EdgeS001G003082E2LogDown) / q11EdgeS001G003082E2LogDown)) + ((q11EdgeS001G003082E2LogK : Rat) * L2.lo)) = N3.frac (-257767257887979606326242826849912321099948082719297670052799094297236650473498245259853975730759947923299755920736498802900237221439344244442867964327923980635536926262121) (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1956821159935 : Int) * 144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 ≤ (-257767258224891559019924703935589569649115493430014583229021754233596367753359592624977636324398816258425475840041886940244239521505027811586599551712840481779885344734359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3558661546078048286654432105770412892469355224569784074079756396280201693195616100051647099344396678213185018529206303191715243135496737714897134210194876478025594044416 rfl
  have hInt115 : (-257767258224891559019924703935589569649115493430014583229021754233596367753359592624977636324398816258425475840041886940244239521505027811586599551712840481779885344734359 : Int) * 1099511627776 < ((-1956821159935 : Int)+1) * 144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141277311960885122164026135232716387041896498499376566643448779416471330613048788770014500163337001998037108659972460340586624407201281243059165617533805123521974405955583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogK : Rat) * L2.hi))) = N3.frac (-1956821159935) 1099511627776 := root129_rdn_cert (-1956821159935 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1956821157377 : Int)-1) * 144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 < (-257767257887979606326242826849912321099948082719297670052799094297236650473498245259853975730759947923299755920736498802900237221439344244442867964327923980635536926262121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96583927662119791080590315259017100790471637416390164996986997446117079637937034184531690679631367585546927228352220377884959960332708498854370167867291213779656039727103 rfl
  have hInt119 : (-257767257887979606326242826849912321099948082719297670052799094297236650473498245259853975730759947923299755920736498802900237221439344244442867964327923980635536926262121 : Int) * 1099511627776 ≤ (-1956821157377 : Int) * 144835973506963170450680567338486799934365853723946350717528535812751532306244404870066147262681398676250293678501666643778339650336777980774062751744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48252045844843379370090252079469699143894216307556185720541538366634452668307370685534456583050031090703366450149446265893379690004069481919692583876708786220343960272896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogUp - q11EdgeS001G003082E2LogDown) / q11EdgeS001G003082E2LogDown)) + ((q11EdgeS001G003082E2LogK : Rat) * L2.lo))) = N3.frac (-1956821157377) 1099511627776 := root129_rup_cert (-1956821157377 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082E2LogPositive.lo = N3.frac (-1956821159935) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G003082E2LogPositive.hi = N3.frac (-1956821157377) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1956821159935 : Int) * 1099511627776 = (-1956821159935 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogK : Rat) * L2.hi))) = q11EdgeS001G003082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1956821157377 : Int) * 1099511627776 = (-1956821157377 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082E2LogY * q11EdgeS001G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082E2LogY) * q11EdgeS001G003082E2LogP6) / ((1 : Rat) - (q11EdgeS001G003082E2LogY ^ 2))))) + ((q11EdgeS001G003082E2LogUp - q11EdgeS001G003082E2LogDown) / q11EdgeS001G003082E2LogDown)) + ((q11EdgeS001G003082E2LogK : Rat) * L2.lo))) = q11EdgeS001G003082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082E2LogValue : QI := ⟨((-1956821159935 : Rat) / 1099511627776), ((-1956821157377 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082E2LogValue_exact : logI q11EdgeS001G003082E2LogArgument = q11EdgeS001G003082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082E2LogArgument q11EdgeS001G003082E2LogK q11EdgeS001G003082E2LogPositive q11EdgeS001G003082E2LogValue q11EdgeS001G003082E2LogK_exact q11EdgeS001G003082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E2LogArgument = N3.frac (16509928386673774876608124988311566940721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (16509928386673774876608124988311566940721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16509928386673774876608124988311566940720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082E2LogPositive.lo = N3.frac (-1956821159935) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G003082E2LogPositive.hi = N3.frac (-1956821157377) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082E2LogValue.lo = N3.frac (-1956821159935) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G003082E2LogValue.hi = N3.frac (-1956821157377) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1956821159935 : Int) * 1099511627776 = (-1956821159935 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G003082E2LogPositive.lo = q11EdgeS001G003082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1956821157377 : Int) * 1099511627776 = (-1956821157377 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082E2LogPositive.hi = q11EdgeS001G003082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082E2AtanMagnitude : Rat := ((126251469274232333561 : Rat) / 23885034912500000000)
def q11EdgeS001G003082E2AtanReduced : Rat := ((23885034912500000000 : Rat) / 126251469274232333561)
def q11EdgeS001G003082E2AtanRatio : Rat := ((-30711329624232333561 : Rat) / 528890912009429334244)
def q11EdgeS001G003082E2AtanDown : Rat := ((-15961450301 : Rat) / 274877906944)
def q11EdgeS001G003082E2AtanUp : Rat := ((-63845801203 : Rat) / 1099511627776)
def q11EdgeS001G003082E2AtanIndex : Nat := 1
theorem q11EdgeS001G003082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082E2AtanArgument = q11EdgeS001G003082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082E2AtanArgument = N3.frac (126251469274232333561) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (126251469274232333561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126251469274232333561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082E2AtanMagnitude = N3.frac (126251469274232333561) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126251469274232333561 : Int) * 23885034912500000000 = (126251469274232333561 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082E2AtanArgument = q11EdgeS001G003082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082E2AtanMagnitude = q11EdgeS001G003082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G003082E2AtanMagnitude = N3.frac (126251469274232333561) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (126251469274232333561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102366434361732333560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (126251469274232333561 : Int) = (23885034912500000000 : Int) * 1 * (126251469274232333561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082E2AtanMagnitude) = N3.frac (23885034912500000000) (126251469274232333561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082E2AtanReduced = N3.frac (23885034912500000000) (126251469274232333561) := rfl
  have hInt14 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 126251469274232333561 = (23885034912500000000 : Int) * 126251469274232333561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082E2AtanMagnitude) = q11EdgeS001G003082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082E2AtanIndex_exact : atIdx q11EdgeS001G003082E2AtanReduced = q11EdgeS001G003082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G003082E2AtanReduced = N3.frac (23885034912500000000) (126251469274232333561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (126251469274232333561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126251469274232333560 rfl
  have hInt12 : (1 : Int) * 126251469274232333561 ≤ (23885034912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64828810025767666439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G003082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (126251469274232333561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126251469274232333560 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (23885034912500000000 : Int) * 8 < (3 : Int) * 126251469274232333561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187674128522697000682 rfl
  have hBridge25 : q11EdgeS001G003082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G003082E2AtanIndex]
theorem q11EdgeS001G003082E2AtanRatio_exact : (q11EdgeS001G003082E2AtanReduced - (q11EdgeS001G003082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082E2AtanReduced * ((q11EdgeS001G003082E2AtanIndex : Rat) / 4)) = q11EdgeS001G003082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G003082E2AtanReduced = N3.frac (23885034912500000000) (126251469274232333561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G003082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G003082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G003082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (505005877096929334244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 4 - (1 : Int) * 126251469274232333561) * (505005877096929334244 : Int) = (-30711329624232333561 : Int) * 126251469274232333561 * 4 := rfl
  have hBridge16 : (q11EdgeS001G003082E2AtanReduced - ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-30711329624232333561) (505005877096929334244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (1 : Int) * (126251469274232333561 : Int) = (5971258728125000000 : Int) * 126251469274232333561 * 4 := rfl
  have hBridge22 : (q11EdgeS001G003082E2AtanReduced * ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5971258728125000000) (126251469274232333561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 126251469274232333561 + (5971258728125000000 : Int) * 1) * (126251469274232333561 : Int) = (132222728002357333561 : Int) * 1 * 126251469274232333561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082E2AtanReduced * ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (132222728002357333561) (126251469274232333561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (505005877096929334244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126251469274232333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (528890912009429334244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132222728002357333561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-30711329624232333561 : Int) * 126251469274232333561 * (528890912009429334244 : Int) = (-30711329624232333561 : Int) * 505005877096929334244 * (132222728002357333561 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082E2AtanReduced - ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082E2AtanReduced * ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-30711329624232333561) (528890912009429334244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082E2AtanRatio = N3.frac (-30711329624232333561) (528890912009429334244) := rfl
  have hInt35 : (528890912009429334244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (528890912009429334244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-30711329624232333561 : Int) * 528890912009429334244 = (-30711329624232333561 : Int) * 528890912009429334244 := rfl
  have hBridge38 : ((q11EdgeS001G003082E2AtanReduced - ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082E2AtanReduced * ((q11EdgeS001G003082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082E2AtanDown_exact : rdn q11EdgeS001G003082E2AtanRatio = q11EdgeS001G003082E2AtanDown := by
  have hBridge1 : q11EdgeS001G003082E2AtanRatio = N3.frac (-30711329624232333561) (528890912009429334244) := rfl
  have hInt2 : 0 < (528890912009429334244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-63845801204 : Int) * 528890912009429334244 ≤ (-30711329624232333561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451297959562389039440 rfl
  have hInt4 : (-30711329624232333561 : Int) * 1099511627776 < ((-63845801204 : Int)+1) * 528890912009429334244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77592952447040294803 rfl
  have hBridge5 : (rdn q11EdgeS001G003082E2AtanRatio) = N3.frac (-63845801204) 1099511627776 := root129_rdn_cert (-63845801204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-63845801204 : Int) * 274877906944 = (-15961450301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082E2AtanRatio) = q11EdgeS001G003082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082E2AtanUp_exact : rup q11EdgeS001G003082E2AtanRatio = q11EdgeS001G003082E2AtanUp := by
  have hBridge1 : q11EdgeS001G003082E2AtanRatio = N3.frac (-30711329624232333561) (528890912009429334244) := rfl
  have hInt2 : 0 < (528890912009429334244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-63845801203 : Int)-1) * 528890912009429334244 < (-30711329624232333561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451297959562389039439 rfl
  have hInt4 : (-30711329624232333561 : Int) * 1099511627776 ≤ (-63845801203 : Int) * 528890912009429334244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77592952447040294804 rfl
  have hBridge5 : (rup q11EdgeS001G003082E2AtanRatio) = N3.frac (-63845801203) 1099511627776 := root129_rup_cert (-63845801203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082E2AtanUp = N3.frac (-63845801203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-63845801203 : Int) * 1099511627776 = (-63845801203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082E2AtanRatio) = q11EdgeS001G003082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082E2AtanH0 : Rat := ((8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G003082E2AtanH1 : Rat := ((37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G003082E2AtanH2 : Rat := ((298213810112551911971618653830479834994947760437836379764357217694161533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G003082E2AtanH3 : Rat := ((563711947150609607241021961515431319375422522095 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G003082E2AtanH4 : Rat := ((828843589923655920695087 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G003082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082E2AtanP1 : Rat := ((254767895711292990601 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G003082E2AtanP2 : Rat := ((64906680685160261393280828268114274341201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G003082E2AtanP3 : Rat := ((16536138455763104547347729809113572639225592188864818360051801 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G003082E2AtanP4 : Rat := ((4212877197565356139384649533575805855817606499499752121860631694364792922566122401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G003082E2AtanP5 : Rat := ((1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G003082E2AtanP6 : Rat := ((273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G003082E2AtanH6_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 6 0 = q11EdgeS001G003082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082E2AtanH5_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 5 1 = q11EdgeS001G003082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-254767895711292990601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH6)) = q11EdgeS001G003082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E2AtanDown ^ 2) 5 0 q11EdgeS001G003082E2AtanH6 q11EdgeS001G003082E2AtanH5 q11EdgeS001G003082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3fd0ec3fd94e9c58 : q11EdgeS001G003082E2AtanH4 = N3.frac (828843589923655920695087) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanH4_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 4 2 = q11EdgeS001G003082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH4 = N3.frac (828843589923655920695087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3fd0ec3fd94e9c58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-254767895711292990601 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-254767895711292990601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH5) = N3.frac (-254767895711292990601) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-254767895711292990601 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828843589923655920695087 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH5)) = N3.frac (828843589923655920695087) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828843589923655920695087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828843589923655920695087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH5)) = q11EdgeS001G003082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E2AtanDown ^ 2) 4 1 q11EdgeS001G003082E2AtanH5 q11EdgeS001G003082E2AtanH4 q11EdgeS001G003082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ad0739cb371d31f0 : q11EdgeS001G003082E2AtanH3 = N3.frac (563711947150609607241021961515431319375422522095) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanH3_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 3 3 = q11EdgeS001G003082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH3 = N3.frac (563711947150609607241021961515431319375422522095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad0739cb371d31f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E2AtanH4 = N3.frac (828843589923655920695087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3fd0ec3fd94e9c58
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-254767895711292990601 : Int) * (828843589923655920695087 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-211162737278643665437040340938393518877877287 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH4) = N3.frac (-211162737278643665437040340938393518877877287) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-211162737278643665437040340938393518877877287 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563711947150609607241021961515431319375422522095 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH4)) = N3.frac (563711947150609607241021961515431319375422522095) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563711947150609607241021961515431319375422522095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563711947150609607241021961515431319375422522095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH4)) = q11EdgeS001G003082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E2AtanDown ^ 2) 3 2 q11EdgeS001G003082E2AtanH4 q11EdgeS001G003082E2AtanH3 q11EdgeS001G003082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f6b58681d711d8b6 : q11EdgeS001G003082E2AtanH2 = N3.frac (298213810112551911971618653830479834994947760437836379764357217694161533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanH2_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 2 4 = q11EdgeS001G003082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH2 = N3.frac (298213810112551911971618653830479834994947760437836379764357217694161533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f6b58681d711d8b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E2AtanH3 = N3.frac (563711947150609607241021961515431319375422522095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad0739cb371d31f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-254767895711292990601 : Int) * (563711947150609607241021961515431319375422522095 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-143615706562876414329841890878765982868179383858697581223922549829095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH3) = N3.frac (-143615706562876414329841890878765982868179383858697581223922549829095) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-143615706562876414329841890878765982868179383858697581223922549829095 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298213810112551911971618653830479834994947760437836379764357217694161533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH3)) = N3.frac (298213810112551911971618653830479834994947760437836379764357217694161533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298213810112551911971618653830479834994947760437836379764357217694161533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298213810112551911971618653830479834994947760437836379764357217694161533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH3)) = q11EdgeS001G003082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E2AtanDown ^ 2) 2 3 q11EdgeS001G003082E2AtanH3 q11EdgeS001G003082E2AtanH2 q11EdgeS001G003082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_190ae803d4984b00 : q11EdgeS001G003082E2AtanH1 = N3.frac (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanH1_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 1 5 = q11EdgeS001G003082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH1 = N3.frac (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_190ae803d4984b00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E2AtanH2 = N3.frac (298213810112551911971618653830479834994947760437836379764357217694161533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f6b58681d711d8b6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-254767895711292990601 : Int) * (298213810112551911971618653830479834994947760437836379764357217694161533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-75975304874421956524710370053278160919409942482093261074581836096503092592522785184744751333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH2) = N3.frac (-75975304874421956524710370053278160919409942482093261074581836096503092592522785184744751333) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-75975304874421956524710370053278160919409942482093261074581836096503092592522785184744751333 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH2)) = N3.frac (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH2)) = q11EdgeS001G003082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E2AtanDown ^ 2) 1 4 q11EdgeS001G003082E2AtanH2 q11EdgeS001G003082E2AtanH1 q11EdgeS001G003082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5f6ad44fd0ee16c4 : q11EdgeS001G003082E2AtanH0 = N3.frac (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanH0_exact : hsum (-q11EdgeS001G003082E2AtanDown ^ 2) 0 6 = q11EdgeS001G003082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge8 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (-254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082E2AtanH0 = N3.frac (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f6ad44fd0ee16c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082E2AtanH1 = N3.frac (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_190ae803d4984b00
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-254767895711292990601 : Int) * (37568449537786880917716165951752030255311725972464408650681293667972463327033939545084438757147 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9571234833877861433997402489944727392827394070695696486811077710842245909012791543461189209464505308203721192575347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH1) = N3.frac (-9571234833877861433997402489944727392827394070695696486811077710842245909012791543461189209464505308203721192575347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9571234833877861433997402489944727392827394070695696486811077710842245909012791543461189209464505308203721192575347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH1)) = N3.frac (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082E2AtanDown ^ 2)) * q11EdgeS001G003082E2AtanH1)) = q11EdgeS001G003082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082E2AtanDown ^ 2) 0 5 q11EdgeS001G003082E2AtanH1 q11EdgeS001G003082E2AtanH0 q11EdgeS001G003082E2AtanH1_exact hBridge33
theorem q11EdgeS001G003082E2AtanP0_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6b057a7890ee8c44 : q11EdgeS001G003082E2AtanP1 = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanP1_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP1 = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6b057a7890ee8c44
  have hBridge2 : q11EdgeS001G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge10 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (254767895711292990601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E2AtanP0 * (q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254767895711292990601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (254767895711292990601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E2AtanP0 * (q11EdgeS001G003082E2AtanDown ^ 2)) = q11EdgeS001G003082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2AtanDown ^ 2) 0 q11EdgeS001G003082E2AtanP0 q11EdgeS001G003082E2AtanP1 q11EdgeS001G003082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89b0c69703941eaa : q11EdgeS001G003082E2AtanP2 = N3.frac (64906680685160261393280828268114274341201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanP2_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP2 = N3.frac (64906680685160261393280828268114274341201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89b0c69703941eaa
  have hBridge2 : q11EdgeS001G003082E2AtanP1 = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6b057a7890ee8c44
  have hBridge3 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge10 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254767895711292990601 : Int) * (254767895711292990601 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (64906680685160261393280828268114274341201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E2AtanP1 * (q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (64906680685160261393280828268114274341201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64906680685160261393280828268114274341201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (64906680685160261393280828268114274341201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E2AtanP1 * (q11EdgeS001G003082E2AtanDown ^ 2)) = q11EdgeS001G003082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2AtanDown ^ 2) 1 q11EdgeS001G003082E2AtanP1 q11EdgeS001G003082E2AtanP2 q11EdgeS001G003082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afda7f4e604d7b0b : q11EdgeS001G003082E2AtanP3 = N3.frac (16536138455763104547347729809113572639225592188864818360051801) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanP3_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP3 = N3.frac (16536138455763104547347729809113572639225592188864818360051801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_afda7f4e604d7b0b
  have hBridge2 : q11EdgeS001G003082E2AtanP2 = N3.frac (64906680685160261393280828268114274341201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89b0c69703941eaa
  have hBridge3 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge10 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64906680685160261393280828268114274341201 : Int) * (254767895711292990601 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16536138455763104547347729809113572639225592188864818360051801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E2AtanP2 * (q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (16536138455763104547347729809113572639225592188864818360051801) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16536138455763104547347729809113572639225592188864818360051801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16536138455763104547347729809113572639225592188864818360051801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E2AtanP2 * (q11EdgeS001G003082E2AtanDown ^ 2)) = q11EdgeS001G003082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2AtanDown ^ 2) 2 q11EdgeS001G003082E2AtanP2 q11EdgeS001G003082E2AtanP3 q11EdgeS001G003082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8d5352f3dad482ce : q11EdgeS001G003082E2AtanP4 = N3.frac (4212877197565356139384649533575805855817606499499752121860631694364792922566122401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanP4_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP4 = N3.frac (4212877197565356139384649533575805855817606499499752121860631694364792922566122401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d5352f3dad482ce
  have hBridge2 : q11EdgeS001G003082E2AtanP3 = N3.frac (16536138455763104547347729809113572639225592188864818360051801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_afda7f4e604d7b0b
  have hBridge3 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge10 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16536138455763104547347729809113572639225592188864818360051801 : Int) * (254767895711292990601 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4212877197565356139384649533575805855817606499499752121860631694364792922566122401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E2AtanP3 * (q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (4212877197565356139384649533575805855817606499499752121860631694364792922566122401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4212877197565356139384649533575805855817606499499752121860631694364792922566122401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4212877197565356139384649533575805855817606499499752121860631694364792922566122401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E2AtanP3 * (q11EdgeS001G003082E2AtanDown ^ 2)) = q11EdgeS001G003082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2AtanDown ^ 2) 3 q11EdgeS001G003082E2AtanP3 q11EdgeS001G003082E2AtanP4 q11EdgeS001G003082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91dc097384888a8e : q11EdgeS001G003082E2AtanP5 = N3.frac (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanP5_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP5 = N3.frac (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91dc097384888a8e
  have hBridge2 : q11EdgeS001G003082E2AtanP4 = N3.frac (4212877197565356139384649533575805855817606499499752121860631694364792922566122401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d5352f3dad482ce
  have hBridge3 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge10 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4212877197565356139384649533575805855817606499499752121860631694364792922566122401 : Int) * (254767895711292990601 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E2AtanP4 * (q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E2AtanP4 * (q11EdgeS001G003082E2AtanDown ^ 2)) = q11EdgeS001G003082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2AtanDown ^ 2) 4 q11EdgeS001G003082E2AtanP4 q11EdgeS001G003082E2AtanP5 q11EdgeS001G003082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1082a816fb21b741 : q11EdgeS001G003082E2AtanP6 = N3.frac (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanP6_exact : (q11EdgeS001G003082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G003082E2AtanP6 = N3.frac (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1082a816fb21b741
  have hBridge2 : q11EdgeS001G003082E2AtanP5 = N3.frac (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91dc097384888a8e
  have hBridge3 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15961450301 : Int) * (-15961450301 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (254767895711292990601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082E2AtanDown ^ 2) = (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanDown) := pow_two q11EdgeS001G003082E2AtanDown
  have hBridge10 : (q11EdgeS001G003082E2AtanDown ^ 2) = N3.frac (254767895711292990601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1073305858513814929447375841516383047424739820338943942127210317360045761404808359351252116775508553001 : Int) * (254767895711292990601 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082E2AtanP5 * (q11EdgeS001G003082E2AtanDown ^ 2)) = N3.frac (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082E2AtanP5 * (q11EdgeS001G003082E2AtanDown ^ 2)) = q11EdgeS001G003082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082E2AtanDown ^ 2) 5 q11EdgeS001G003082E2AtanP5 q11EdgeS001G003082E2AtanP6 q11EdgeS001G003082E2AtanP5_exact hBridge19
def q11EdgeS001G003082E2AtanSeries : QI := ⟨((-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789 : Rat) / (45045 * 2 ^ 494)), ((-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G003082E2AtanShifted : QI := ⟨((41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS001G003082E2AtanPositive : QI := ⟨((304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS001G003082E2AtanValue : QI := ⟨((760763062293 : Rat) / 549755813888), ((380381531147 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0716de81219535f5 : q11EdgeS001G003082E2AtanSeries.lo = N3.frac (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd143ef0ca62a25f : q11EdgeS001G003082E2AtanSeries.hi = N3.frac (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanSeries_exact : atser q11EdgeS001G003082E2AtanRatio = q11EdgeS001G003082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082E2AtanRatio q11EdgeS001G003082E2AtanDown q11EdgeS001G003082E2AtanUp q11EdgeS001G003082E2AtanH0 q11EdgeS001G003082E2AtanP6 q11EdgeS001G003082E2AtanSeries
    q11EdgeS001G003082E2AtanDown_exact q11EdgeS001G003082E2AtanUp_exact q11EdgeS001G003082E2AtanH0_exact q11EdgeS001G003082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E2AtanDown = N3.frac (-15961450301) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G003082E2AtanUp = N3.frac (-63845801203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082E2AtanH0 = N3.frac (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f6ad44fd0ee16c4
  have hBridge7 : q11EdgeS001G003082E2AtanP6 = N3.frac (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1082a816fb21b741
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-15961450301 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15961450300 rfl
  have hBridge11 : q11EdgeS001G003082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-15961450301 : Int) * (8523425732072801542975182219197406637269753641689477597540741212646121875230851881490940846614050038153981652958244493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-136046236216744563542034486668138294148868707082340358347799420688353547011886165208309994104961023812321931938958849103226442393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanH0) = N3.frac (-136046236216744563542034486668138294148868707082340358347799420688353547011886165208309994104961023812321931938958849103226442393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G003082E2AtanDown) = N3.frac (15961450301) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15961450301) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15961450301 : Int) * (273443875028167391926746654857048299569913247489832132941970076837856511949104525490162308309426903957743862511735403343601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) = N3.frac (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) / (13 : Rat)) = N3.frac (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-136046236216744563542034486668138294148868707082340358347799420688353547011886165208309994104961023812321931938958849103226442393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanH0) - (((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) / (13 : Rat))) = N3.frac (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-136046236216744563542034486668138294148868707082340358347799420688353547011886165208309994104961023812321931938958849103226442393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4364560821374948801347555364118776693141729974690468592786080298476597950844844525065413348504356857313828865568841669731076587873901 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-133631718694348347093121751056449804979729594130368701025541124100268409793318792624256210330284105309138677628524264944509135882301605349678793288754859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanH0) + (((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) / (13 : Rat))) = N3.frac (-133631718694348347093121751056449804979729594130368701025541124100268409793318792624256210330284105309138677628524264944509135882301605349678793288754859) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-63845801203 : Int) * 274877906944 - (-15961450301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS001G003082E2AtanUp - q11EdgeS001G003082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-133631718694348347093121751056449804979729594130368701025541124100268409793318792624256210330284105309138677628524264944509135882301605349678793288754859 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanH0) + (((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G003082E2AtanUp - q11EdgeS001G003082E2AtanDown)) = N3.frac (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G003082E2AtanSeries.lo = N3.frac (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0716de81219535f5
  have hBridge53 : q11EdgeS001G003082E2AtanSeries.hi = N3.frac (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd143ef0ca62a25f
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanH0) - (((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) / (13 : Rat))) = q11EdgeS001G003082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G003082E2AtanDown * q11EdgeS001G003082E2AtanH0) + (((-q11EdgeS001G003082E2AtanDown) * q11EdgeS001G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G003082E2AtanUp - q11EdgeS001G003082E2AtanDown)) = q11EdgeS001G003082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d78bd458bb4569d6 : q11EdgeS001G003082E2AtanShifted.lo = N3.frac (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_098fe741695d01d7 : q11EdgeS001G003082E2AtanShifted.hi = N3.frac (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanShifted_exact : atanS q11EdgeS001G003082E2AtanReduced = q11EdgeS001G003082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082E2AtanReduced q11EdgeS001G003082E2AtanRatio q11EdgeS001G003082E2AtanIndex q11EdgeS001G003082E2AtanSeries q11EdgeS001G003082E2AtanShifted
    q11EdgeS001G003082E2AtanIndex_exact q11EdgeS001G003082E2AtanRatio_exact q11EdgeS001G003082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G003082E2AtanSeries.lo = N3.frac (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0716de81219535f5
  have hBridge9 : q11EdgeS001G003082E2AtanSeries.hi = N3.frac (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd143ef0ca62a25f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-133631718694348377339528243184844998318288267473491184497729848705215757800855261067080009685056664012453182763717286129343174274374376586039547254888789 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G003082E2AtanSeries.lo) = N3.frac (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-133631718692252958271624431863822970360445423618371275419642868610644107327904911233339857725085495652856982920640453886220863243260577117335692669265579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G003082E2AtanSeries.hi) = N3.frac (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G003082E2AtanShifted.lo = N3.frac (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d78bd458bb4569d6
  have hBridge21 : q11EdgeS001G003082E2AtanShifted.hi = N3.frac (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_098fe741695d01d7
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G003082E2AtanSeries.lo) = q11EdgeS001G003082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G003082E2AtanSeries.hi) = q11EdgeS001G003082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G003082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3162b6779f60c2ff : q11EdgeS001G003082E2AtanPositive.lo = N3.frac (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7b0038e225e4ceb : q11EdgeS001G003082E2AtanPositive.hi = N3.frac (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082E2AtanPositive_exact : atanP q11EdgeS001G003082E2AtanMagnitude = q11EdgeS001G003082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082E2AtanMagnitude q11EdgeS001G003082E2AtanReduced q11EdgeS001G003082E2AtanShifted q11EdgeS001G003082E2AtanPositive
    q11EdgeS001G003082E2AtanReduced_exact q11EdgeS001G003082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E2AtanMagnitude = N3.frac (126251469274232333561) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (126251469274232333561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102366434361732333560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082E2AtanShifted.lo = N3.frac (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d78bd458bb4569d6
  have hBridge24 : q11EdgeS001G003082E2AtanShifted.hi = N3.frac (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_098fe741695d01d7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (41081971627206817899179741167571268056369548220221253968662496273498103091651829035622224628985946990277139988322532850332249206636831532451907962918944154307554780997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082E2AtanShifted.hi) = N3.frac (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (41081971627006983164023527400622727234144588091981156522487928323755122287873997080798566134101795910527689017770329837213816316215180150014161622700602423682857621691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082E2AtanShifted.lo) = N3.frac (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082E2AtanPositive.lo = N3.frac (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3162b6779f60c2ff
  have hBridge46 : q11EdgeS001G003082E2AtanPositive.hi = N3.frac (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b7b0038e225e4ceb
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082E2AtanShifted.hi) = q11EdgeS001G003082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082E2AtanShifted.lo) = q11EdgeS001G003082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082E2AtanValue_exact : atanI q11EdgeS001G003082E2AtanArgument = q11EdgeS001G003082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082E2AtanArgument q11EdgeS001G003082E2AtanMagnitude q11EdgeS001G003082E2AtanPositive q11EdgeS001G003082E2AtanValue
    q11EdgeS001G003082E2AtanMagnitude_exact q11EdgeS001G003082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E2AtanArgument = N3.frac (126251469274232333561) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (126251469274232333561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126251469274232333561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082E2AtanPositive.lo = N3.frac (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3162b6779f60c2ff
  have hBridge10 : q11EdgeS001G003082E2AtanPositive.hi = N3.frac (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b7b0038e225e4ceb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1521526124586 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116463816726521505215855574164850404751383211211087496413992202306245645765512165570878430320729781447409338797145421511346034422005100337017091988917645503177601056768 rfl
  have hInt13 : (304049380595660446401002253089780465045973427126998549333145478402881713949874930419113977546927615657522662225552717584695666263065234880222038834610141483969453152443 : Int) * 1099511627776 < ((1521526124586 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103253626162515791756931999610201433127438044001949418414837055891136963570638369363995301573793649553988167628422955564162487553734807181142034539082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS001G003082E2AtanPositive.lo) = N3.frac (1521526124586) 1099511627776 := root129_rdn_cert (1521526124586 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1521526124588 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116466989983188077190207400962973827618893882818926399037755447900063549806604198850933667805514032842023938708832043757584591265807057639841843437981535917718963748863 rfl
  have hInt17 : (304049380595860281137257054071174192353062325124113905968714152628689879327796908664924549088492519411946481855577537752821086685614728148037327784707182752184945944389 : Int) * 1099511627776 ≤ (1521526124588 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103250452905849219782580172812078010259927372394110515791073810297319059529546336083940064089009398159373567716736333317923930709932849878317283090018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS001G003082E2AtanPositive.hi) = N3.frac (1521526124588) 1099511627776 := root129_rup_cert (1521526124588 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082E2AtanValue.lo = N3.frac (760763062293) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G003082E2AtanValue.hi = N3.frac (380381531147) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1521526124586 : Int) * 549755813888 = (760763062293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082E2AtanPositive.lo) = q11EdgeS001G003082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1521526124588 : Int) * 274877906944 = (380381531147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082E2AtanPositive.hi) = q11EdgeS001G003082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082E2 : EV := ⟨⟨((-361196075139 : Rat) / 549755813888), ((-722392149761 : Rat) / 1099511627776)⟩, ⟨((-1956821159935 : Rat) / 2199023255552), ((-1956821157377 : Rat) / 2199023255552)⟩, ⟨((760763062293 : Rat) / 549755813888), ((380381531147 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G003082E2AtU_exact : edge q11EdgeS001G003082E2U q11EdgeS001G003082Y = q11EdgeS001G003082E2 := by
  refine q11Edge082_exact q11EdgeS001G003082E2U q11EdgeS001G003082Y q11EdgeS001G003082E2LogArgument q11EdgeS001G003082E2AtanArgument q11EdgeS001G003082E2LogValue q11EdgeS001G003082E2AtanValue q11EdgeS001G003082E2
    q11EdgeS001G003082E2LogArgument_exact q11EdgeS001G003082E2AtanArgument_exact q11EdgeS001G003082E2LogValue_exact q11EdgeS001G003082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082E2U = N3.frac (126251469274232333561) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (126251469274232333561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126251469274232333561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082E2LogValue.lo = N3.frac (-1956821159935) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G003082E2LogValue.hi = N3.frac (-1956821157377) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1956821159935 : Int) * (2199023255552 : Int) = (-1956821159935 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) = N3.frac (-1956821159935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1956821157377 : Int) * (2199023255552 : Int) = (-1956821157377 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) = N3.frac (-1956821157377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082E2AtanValue.lo = N3.frac (760763062293) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G003082E2AtanValue.hi = N3.frac (380381531147) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1956821159935 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4155844415487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4155844415487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126251469274232333561 : Int) * (-4155844415487 : Int) * (687960294507920340055375216640000 : Int) = (-524681463530347012378450058259207 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) - (1 : Rat))) = N3.frac (-524681463530347012378450058259207) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (82687535397586579333578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (760763062293 : Int) * (82687535397586579333578752 : Int) = (8735986684138806396328125 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.lo) = N3.frac (8735986684138806396328125) (82687535397586579333578752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (82687535397586579333578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-524681463530347012378450058259207 : Int) * 82687535397586579333578752 + (8735986684138806396328125 : Int) * 687960294507920340055375216640000) * (687960294507920340055375216640000 : Int) = (-451998054318312143161000058259207 : Int) * 687960294507920340055375216640000 * 82687535397586579333578752 := rfl
  have hBridge57 : ((q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.lo)) = N3.frac (-451998054318312143161000058259207) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1956821157377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4155844412929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4155844412929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126251469274232333561 : Int) * (-4155844412929 : Int) * (687960294507920340055375216640000 : Int) = (-524681463207395753974963749010169 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) - (1 : Rat))) = N3.frac (-524681463207395753974963749010169) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537468980084312765668261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (380381531147 : Int) * (537468980084312765668261888 : Int) = (56783913446976882310234375 : Int) * 62569624288509689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.hi) = N3.frac (56783913446976882310234375) (537468980084312765668261888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537468980084312765668261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-524681463207395753974963749010169 : Int) * 537468980084312765668261888 + (56783913446976882310234375 : Int) * 687960294507920340055375216640000) * (687960294507920340055375216640000 : Int) = (-451998053995265344617863749010169 : Int) * 687960294507920340055375216640000 * 537468980084312765668261888 := rfl
  have hBridge77 : ((q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.hi)) = N3.frac (-451998053995265344617863749010169) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687960294507920340055375216640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-722392150278 : Int) * 687960294507920340055375216640000 ≤ (-451998054318312143161000058259207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350477782717156244068164716986368 rfl
  have hInt80 : (-451998054318312143161000058259207 : Int) * 1099511627776 < ((-722392150278 : Int)+1) * 687960294507920340055375216640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337482511790764095987210499653631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.lo))) = N3.frac (-722392150278) 1099511627776 := root129_rdn_cert (-722392150278 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687960294507920340055375216640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-722392149761 : Int)-1) * 687960294507920340055375216640000 < (-451998053995265344617863749010169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556677130619609510153248472825855 rfl
  have hInt84 : (-451998053995265344617863749010169 : Int) * 1099511627776 ≤ (-722392149761 : Int) * 687960294507920340055375216640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131283163888310829902126743814144 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.hi))) = N3.frac (-722392149761) 1099511627776 := root129_rup_cert (-722392149761 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082E2.g.lo = N3.frac (-361196075139) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-722392150278 : Int) * 549755813888 = (-361196075139 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.lo))) = q11EdgeS001G003082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082E2.g.hi = N3.frac (-722392149761) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-722392149761 : Int) * 1099511627776 = (-722392149761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082E2AtanValue.hi))) = q11EdgeS001G003082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082E2.l.lo = N3.frac (-1956821159935) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1956821159935 : Int) * 2199023255552 = (-1956821159935 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.lo) = q11EdgeS001G003082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082E2.l.hi = N3.frac (-1956821157377) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1956821157377 : Int) * 2199023255552 = (-1956821157377 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082E2LogValue.hi) = q11EdgeS001G003082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082E2.a.lo = N3.frac (760763062293) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (760763062293 : Int) * 549755813888 = (760763062293 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G003082E2AtanValue.lo = q11EdgeS001G003082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082E2.a.hi = N3.frac (380381531147) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (380381531147 : Int) * 274877906944 = (380381531147 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G003082E2AtanValue.hi = q11EdgeS001G003082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082E2_exact : edge (q11EdgeS001G003082X - 2) q11EdgeS001G003082Y = q11EdgeS001G003082E2 := by
  rw [q11EdgeS001G003082E2U_exact]
  exact q11EdgeS001G003082E2AtU_exact

end Li2Lean.P0.Q11Data
end
