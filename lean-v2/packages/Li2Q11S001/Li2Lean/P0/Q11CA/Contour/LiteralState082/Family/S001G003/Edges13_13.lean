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
def q11EdgeS001G003082F04U : Rat := ((2159764258650797226061 : Rat) / 312848121442548445000)
def q11EdgeS001G003082F04LogArgument : Rat := ((4665152147838199084410381134924692337575721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082F04AtanArgument : Rat := ((2159764258650797226061 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082F04U_exact : q11EdgeS001G003082X + frequencyEdge 4 = q11EdgeS001G003082F04U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 2 + (9 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (2159764258650797226061 : Int) * 312848121442548445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G003082X + frequencyEdge 4) = N3.frac (2159764258650797226061) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082F04U = N3.frac (2159764258650797226061) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2159764258650797226061 : Int) * 312848121442548445000 = (2159764258650797226061 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X + frequencyEdge 4) = q11EdgeS001G003082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082F04LogArgument_exact : q11EdgeS001G003082F04U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082F04LogArgument := by
  have hBridge1 : q11EdgeS001G003082F04U = N3.frac (2159764258650797226061) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2159764258650797226061 : Int) * (2159764258650797226061 : Int) * (97873947090131540135292816171918025000000 : Int) = (4664581652945427740527724884924692337575721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082F04U * q11EdgeS001G003082F04U) = N3.frac (4664581652945427740527724884924692337575721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04U ^ 2) = (q11EdgeS001G003082F04U * q11EdgeS001G003082F04U) := pow_two q11EdgeS001G003082F04U
  have hBridge8 : (q11EdgeS001G003082F04U ^ 2) = N3.frac (4664581652945427740527724884924692337575721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4664581652945427740527724884924692337575721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (4665152147838199084410381134924692337575721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082F04U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (4665152147838199084410381134924692337575721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082F04LogArgument = N3.frac (4665152147838199084410381134924692337575721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4665152147838199084410381134924692337575721 : Int) * 97873947090131540135292816171918025000000 = (4665152147838199084410381134924692337575721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082F04U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082F04AtanArgument_exact : q11EdgeS001G003082F04U / q11EdgeS001G003082Y = q11EdgeS001G003082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G003082F04U = N3.frac (2159764258650797226061) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2159764258650797226061 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (2159764258650797226061 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082F04U / q11EdgeS001G003082Y) = N3.frac (2159764258650797226061) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082F04AtanArgument = N3.frac (2159764258650797226061) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2159764258650797226061 : Int) * 23885034912500000000 = (2159764258650797226061 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082F04U / q11EdgeS001G003082Y) = q11EdgeS001G003082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082F04LogK : Int := 6
def q11EdgeS001G003082F04LogDown : Rat := ((102359598757 : Rat) / 137438953472)
def q11EdgeS001G003082F04LogUp : Rat := ((818876790057 : Rat) / 1099511627776)
def q11EdgeS001G003082F04LogY : Rat := ((-35079354715 : Rat) / 239798552229)
theorem q11EdgeS001G003082F04LogK_exact : logRed q11EdgeS001G003082F04LogArgument = q11EdgeS001G003082F04LogK := by
  have hBridge1 : q11EdgeS001G003082F04LogArgument = N3.frac (4665152147838199084410381134924692337575721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-37101864693228364266024718667393342945319 : Int) * 4665152147838199084410381134924692337575721 + (1768456764117450143500835196876368601583213 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082F04LogArgument.num = (4665152147838199084410381134924692337575721 : Int) ∧ q11EdgeS001G003082F04LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (-37101864693228364266024718667393342945319) (1768456764117450143500835196876368601583213) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4665152147838199084410381134924692337575721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4665152147838199084410381134924692337575721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4665152147838199084410381134924692337575721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3131966306884209284329370117501376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4665152147838199084410381134924692337575721 : Int) * 1 * (3131966306884209284329370117501376800000000 : Int) = (4665152147838199084410381134924692337575721 : Int) * 97873947090131540135292816171918025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082F04LogArgument / pow2z (5 : Int)) = N3.frac (4665152147838199084410381134924692337575721) (3131966306884209284329370117501376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3131966306884209284329370117501376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131966306884209284329370117501376799999999 rfl
  have hInt41 : (4 : Int) * 3131966306884209284329370117501376800000000 < (4665152147838199084410381134924692337575721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467591215977760115913662934768569812727162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G003082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4665152147838199084410381134924692337575721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G003082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G003082F04LogDown_exact : rdn (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK) = q11EdgeS001G003082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogArgument = N3.frac (4665152147838199084410381134924692337575721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263932613768418568658740235002753600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4665152147838199084410381134924692337575721 : Int) * 1 * (6263932613768418568658740235002753600000000 : Int) = (4665152147838199084410381134924692337575721 : Int) * 97873947090131540135292816171918025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK) = N3.frac (4665152147838199084410381134924692337575721) (6263932613768418568658740235002753600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263932613768418568658740235002753600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818876790056 : Int) * 6263932613768418568658740235002753600000000 ≤ (4665152147838199084410381134924692337575721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2508247521715737925820792974777284766826496 rfl
  have hInt18 : (4665152147838199084410381134924692337575721 : Int) * 1099511627776 < ((818876790056 : Int)+1) * 6263932613768418568658740235002753600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3755685092052680642837947260225468833173503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK)) = N3.frac (818876790056) 1099511627776 := root129_rdn_cert (818876790056 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F04LogDown = N3.frac (102359598757) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818876790056 : Int) * 137438953472 = (102359598757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK)) = q11EdgeS001G003082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F04LogUp_exact : rup (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK) = q11EdgeS001G003082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogArgument = N3.frac (4665152147838199084410381134924692337575721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263932613768418568658740235002753600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4665152147838199084410381134924692337575721 : Int) * 1 * (6263932613768418568658740235002753600000000 : Int) = (4665152147838199084410381134924692337575721 : Int) * 97873947090131540135292816171918025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK) = N3.frac (4665152147838199084410381134924692337575721) (6263932613768418568658740235002753600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263932613768418568658740235002753600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818876790057 : Int)-1) * 6263932613768418568658740235002753600000000 < (4665152147838199084410381134924692337575721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508247521715737925820792974777284766826495 rfl
  have hInt18 : (4665152147838199084410381134924692337575721 : Int) * 1099511627776 ≤ (818876790057 : Int) * 6263932613768418568658740235002753600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3755685092052680642837947260225468833173504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK)) = N3.frac (818876790057) 1099511627776 := root129_rup_cert (818876790057 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082F04LogUp = N3.frac (818876790057) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818876790057 : Int) * 1099511627776 = (818876790057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082F04LogArgument / pow2z q11EdgeS001G003082F04LogK)) = q11EdgeS001G003082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082F04LogY_exact : logCoordinate q11EdgeS001G003082F04LogDown = q11EdgeS001G003082F04LogY := by
  have hBridge1 : q11EdgeS001G003082F04LogDown = N3.frac (102359598757) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102359598757 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35079354715 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082F04LogDown - (1 : Rat)) = N3.frac (-35079354715) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102359598757 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239798552229 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082F04LogDown + (1 : Rat)) = N3.frac (239798552229) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35079354715 : Int) * 137438953472 * (239798552229 : Int) = (-35079354715 : Int) * 137438953472 * (239798552229 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082F04LogDown - (1 : Rat)) / (q11EdgeS001G003082F04LogDown + (1 : Rat))) = N3.frac (-35079354715) (239798552229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082F04LogDown = ((q11EdgeS001G003082F04LogDown - (1 : Rat)) / (q11EdgeS001G003082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082F04LogDown = N3.frac (-35079354715) (239798552229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt23 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35079354715 : Int) * 239798552229 = (-35079354715 : Int) * 239798552229 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082F04LogDown = q11EdgeS001G003082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082F04LogH0 : Rat := ((48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252 : Rat) / 48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477)
def q11EdgeS001G003082F04LogH1 : Rat := ((284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639 : Rat) / 841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797)
def q11EdgeS001G003082F04LogH2 : Rat := ((14868563280858974018623119596522844305472823744079284496031889072484192 : Rat) / 73204886219074724163884074846146289488106619215570398052139873721696585)
def q11EdgeS001G003082F04LogH3 : Rat := ((36988985270163615436732551932644082490367291591 : Rat) / 254610876602597295268423502222803866970772327037)
def q11EdgeS001G003082F04LogH4 : Rat := ((71512428034150664903764 : Rat) / 632536802162368849552851)
def q11EdgeS001G003082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F04LogP1 : Rat := ((1230561127220792731225 : Rat) / 57503345651124440868441)
def q11EdgeS001G003082F04LogP2 : Rat := ((1514280687826908033388037611311795090000625 : Rat) / 3306634761072692146343162366529920350269770481)
def q11EdgeS001G003082F04LogP3 : Rat := ((1863414950140957299397911826032868828788791723683157680707015625 : Rat) / 190142561607986296529569025574405946722354855105377657278285386290121)
def q11EdgeS001G003082F04LogP4 : Rat := ((2293046001525533699453089958959800005129029753794263339829211205162247843862500390625 : Rat) / 10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361)
def q11EdgeS001G003082F04LogP5 : Rat := ((2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625 : Rat) / 628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201)
def q11EdgeS001G003082F04LogP6 : Rat := ((3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625 : Rat) / 36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641)
theorem q11EdgeS001G003082F04LogH6_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 6 0 = q11EdgeS001G003082F04LogH6 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082F04LogH5_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 5 1 = q11EdgeS001G003082F04LogH5 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1230561127220792731225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57503345651124440868441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH6)) = q11EdgeS001G003082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 5 0 q11EdgeS001G003082F04LogH6 q11EdgeS001G003082F04LogH5 q11EdgeS001G003082F04LogH6_exact hBridge32
theorem q11EdgeS001G003082F04LogH4_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 4 2 = q11EdgeS001G003082F04LogH4 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH4 = N3.frac (71512428034150664903764) (632536802162368849552851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (632536802162368849552851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1230561127220792731225 : Int) * (1 : Int) * (632536802162368849552851 : Int) = (1230561127220792731225 : Int) * 57503345651124440868441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH5) = N3.frac (1230561127220792731225) (632536802162368849552851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (632536802162368849552851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (632536802162368849552851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 632536802162368849552851 + (1230561127220792731225 : Int) * 9) * (632536802162368849552851 : Int) = (71512428034150664903764 : Int) * 9 * 632536802162368849552851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH5)) = N3.frac (71512428034150664903764) (632536802162368849552851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (632536802162368849552851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (632536802162368849552851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71512428034150664903764 : Int) * 632536802162368849552851 = (71512428034150664903764 : Int) * 632536802162368849552851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH5)) = q11EdgeS001G003082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 4 1 q11EdgeS001G003082F04LogH5 q11EdgeS001G003082F04LogH4 q11EdgeS001G003082F04LogH5_exact hBridge32
theorem q11EdgeS001G003082F04LogH3_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 3 3 = q11EdgeS001G003082F04LogH3 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH3 = N3.frac (36988985270163615436732551932644082490367291591) (254610876602597295268423502222803866970772327037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F04LogH4 = N3.frac (71512428034150664903764) (632536802162368849552851) := rfl
  have hInt19 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (632536802162368849552851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36372982371799613609774786031829123852967475291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1230561127220792731225 : Int) * (71512428034150664903764 : Int) * (36372982371799613609774786031829123852967475291 : Int) = (88000414052000260993966557259279805342830900 : Int) * 57503345651124440868441 * 632536802162368849552851 := rfl
  have hBridge23 : ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH4) = N3.frac (88000414052000260993966557259279805342830900) (36372982371799613609774786031829123852967475291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36372982371799613609774786031829123852967475291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (254610876602597295268423502222803866970772327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36372982371799613609774786031829123852967475291 + (88000414052000260993966557259279805342830900 : Int) * 7) * (254610876602597295268423502222803866970772327037 : Int) = (36988985270163615436732551932644082490367291591 : Int) * 7 * 36372982371799613609774786031829123852967475291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH4)) = N3.frac (36988985270163615436732551932644082490367291591) (254610876602597295268423502222803866970772327037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254610876602597295268423502222803866970772327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (254610876602597295268423502222803866970772327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36988985270163615436732551932644082490367291591 : Int) * 254610876602597295268423502222803866970772327037 = (36988985270163615436732551932644082490367291591 : Int) * 254610876602597295268423502222803866970772327037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH4)) = q11EdgeS001G003082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 3 2 q11EdgeS001G003082F04LogH4 q11EdgeS001G003082F04LogH3 q11EdgeS001G003082F04LogH4_exact hBridge32
theorem q11EdgeS001G003082F04LogH2_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 2 4 = q11EdgeS001G003082F04LogH2 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH2 = N3.frac (14868563280858974018623119596522844305472823744079284496031889072484192) (73204886219074724163884074846146289488106619215570398052139873721696585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F04LogH3 = N3.frac (36988985270163615436732551932644082490367291591) (254610876602597295268423502222803866970772327037) := rfl
  have hInt19 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (254610876602597295268423502222803866970772327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14640977243814944832776814969229257897621323843114079610427974744339317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1230561127220792731225 : Int) * (36988985270163615436732551932644082490367291591 : Int) * (14640977243814944832776814969229257897621323843114079610427974744339317 : Int) = (45517207408805837169260925458717281570299980193040977120782865628975 : Int) * 57503345651124440868441 * 254610876602597295268423502222803866970772327037 := rfl
  have hBridge23 : ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH3) = N3.frac (45517207408805837169260925458717281570299980193040977120782865628975) (14640977243814944832776814969229257897621323843114079610427974744339317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14640977243814944832776814969229257897621323843114079610427974744339317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73204886219074724163884074846146289488106619215570398052139873721696585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14640977243814944832776814969229257897621323843114079610427974744339317 + (45517207408805837169260925458717281570299980193040977120782865628975 : Int) * 5) * (73204886219074724163884074846146289488106619215570398052139873721696585 : Int) = (14868563280858974018623119596522844305472823744079284496031889072484192 : Int) * 5 * 14640977243814944832776814969229257897621323843114079610427974744339317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH3)) = N3.frac (14868563280858974018623119596522844305472823744079284496031889072484192) (73204886219074724163884074846146289488106619215570398052139873721696585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73204886219074724163884074846146289488106619215570398052139873721696585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73204886219074724163884074846146289488106619215570398052139873721696585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14868563280858974018623119596522844305472823744079284496031889072484192 : Int) * 73204886219074724163884074846146289488106619215570398052139873721696585 = (14868563280858974018623119596522844305472823744079284496031889072484192 : Int) * 73204886219074724163884074846146289488106619215570398052139873721696585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH3)) = q11EdgeS001G003082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 2 3 q11EdgeS001G003082F04LogH3 q11EdgeS001G003082F04LogH2 q11EdgeS001G003082F04LogH3_exact hBridge32
theorem q11EdgeS001G003082F04LogH1_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 1 5 = q11EdgeS001G003082F04LogH1 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH1 = N3.frac (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639) (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F04LogH2 = N3.frac (14868563280858974018623119596522844305472823744079284496031889072484192) (73204886219074724163884074846146289488106619215570398052139873721696585) := rfl
  have hInt19 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73204886219074724163884074846146289488106619215570398052139873721696585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1230561127220792731225 : Int) * (14868563280858974018623119596522844305472823744079284496031889072484192 : Int) * (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) = (3659335198209501458518636935315209831886853812339469375251784818359562092042880149463459040 : Int) * 57503345651124440868441 * 73204886219074724163884074846146289488106619215570398052139873721696585 := rfl
  have hBridge23 : ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH2) = N3.frac (3659335198209501458518636935315209831886853812339469375251784818359562092042880149463459040) (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 + (3659335198209501458518636935315209831886853812339469375251784818359562092042880149463459040 : Int) * 3) * (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) = (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639 : Int) * 3 * 841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH2)) = N3.frac (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639) (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639 : Int) * 841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 = (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639 : Int) * 841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH2)) = q11EdgeS001G003082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 1 4 q11EdgeS001G003082F04LogH2 q11EdgeS001G003082F04LogH1 q11EdgeS001G003082F04LogH2_exact hBridge32
theorem q11EdgeS001G003082F04LogH0_exact : hsum (q11EdgeS001G003082F04LogY ^ 2) 0 6 = q11EdgeS001G003082F04LogH0 := by
  have hBridge1 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt2 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge6 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge8 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082F04LogH0 = N3.frac (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252) (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082F04LogH1 = N3.frac (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639) (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797) := rfl
  have hInt19 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1230561127220792731225 : Int) * (284294393571988838299087582150430609273700658213673659865374608641092285164418469001550390639 : Int) * (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) = (349841629416498276117460477426009404771616866463441247584227283689084186592564422922890915411703399661650483002775 : Int) * 57503345651124440868441 * 841905175121338010521706835645346198325441413204002571470368471468198169217126766556260794797 := rfl
  have hBridge23 : ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH1) = N3.frac (349841629416498276117460477426009404771616866463441247584227283689084186592564422922890915411703399661650483002775) (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 + (349841629416498276117460477426009404771616866463441247584227283689084186592564422922890915411703399661650483002775 : Int) * 1) * (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) = (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252 : Int) * 1 * 48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH1)) = N3.frac (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252) (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252 : Int) * 48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 = (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252 : Int) * 48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082F04LogY ^ 2) * q11EdgeS001G003082F04LogH1)) = q11EdgeS001G003082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 0 5 q11EdgeS001G003082F04LogH1 q11EdgeS001G003082F04LogH0 q11EdgeS001G003082F04LogH1_exact hBridge32
theorem q11EdgeS001G003082F04LogP0_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F04LogP0 := by
  have hBridge1 : q11EdgeS001G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082F04LogP1_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F04LogP1 := by
  have hBridge1 : q11EdgeS001G003082F04LogP1 = N3.frac (1230561127220792731225) (57503345651124440868441) := rfl
  have hBridge2 : q11EdgeS001G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt4 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge8 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge10 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1230561127220792731225 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 1 * 57503345651124440868441 := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogP0 * (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1230561127220792731225 : Int) * 57503345651124440868441 = (1230561127220792731225 : Int) * 57503345651124440868441 := rfl
  have hBridge19 : (q11EdgeS001G003082F04LogP0 * (q11EdgeS001G003082F04LogY ^ 2)) = q11EdgeS001G003082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 0 q11EdgeS001G003082F04LogP0 q11EdgeS001G003082F04LogP1 q11EdgeS001G003082F04LogP0_exact hBridge19
theorem q11EdgeS001G003082F04LogP2_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F04LogP2 := by
  have hBridge1 : q11EdgeS001G003082F04LogP2 = N3.frac (1514280687826908033388037611311795090000625) (3306634761072692146343162366529920350269770481) := rfl
  have hBridge2 : q11EdgeS001G003082F04LogP1 = N3.frac (1230561127220792731225) (57503345651124440868441) := rfl
  have hBridge3 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt4 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge8 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge10 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge9.trans hBridge8
  have hInt11 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3306634761072692146343162366529920350269770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230561127220792731225 : Int) * (1230561127220792731225 : Int) * (3306634761072692146343162366529920350269770481 : Int) = (1514280687826908033388037611311795090000625 : Int) * 57503345651124440868441 * 57503345651124440868441 := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogP1 * (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (1514280687826908033388037611311795090000625) (3306634761072692146343162366529920350269770481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3306634761072692146343162366529920350269770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3306634761072692146343162366529920350269770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1514280687826908033388037611311795090000625 : Int) * 3306634761072692146343162366529920350269770481 = (1514280687826908033388037611311795090000625 : Int) * 3306634761072692146343162366529920350269770481 := rfl
  have hBridge19 : (q11EdgeS001G003082F04LogP1 * (q11EdgeS001G003082F04LogY ^ 2)) = q11EdgeS001G003082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 1 q11EdgeS001G003082F04LogP1 q11EdgeS001G003082F04LogP2 q11EdgeS001G003082F04LogP1_exact hBridge19
theorem q11EdgeS001G003082F04LogP3_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F04LogP3 := by
  have hBridge1 : q11EdgeS001G003082F04LogP3 = N3.frac (1863414950140957299397911826032868828788791723683157680707015625) (190142561607986296529569025574405946722354855105377657278285386290121) := rfl
  have hBridge2 : q11EdgeS001G003082F04LogP2 = N3.frac (1514280687826908033388037611311795090000625) (3306634761072692146343162366529920350269770481) := rfl
  have hBridge3 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt4 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge8 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge10 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge9.trans hBridge8
  have hInt11 : (3306634761072692146343162366529920350269770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (190142561607986296529569025574405946722354855105377657278285386290121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1514280687826908033388037611311795090000625 : Int) * (1230561127220792731225 : Int) * (190142561607986296529569025574405946722354855105377657278285386290121 : Int) = (1863414950140957299397911826032868828788791723683157680707015625 : Int) * 3306634761072692146343162366529920350269770481 * 57503345651124440868441 := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogP2 * (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (1863414950140957299397911826032868828788791723683157680707015625) (190142561607986296529569025574405946722354855105377657278285386290121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190142561607986296529569025574405946722354855105377657278285386290121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (190142561607986296529569025574405946722354855105377657278285386290121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1863414950140957299397911826032868828788791723683157680707015625 : Int) * 190142561607986296529569025574405946722354855105377657278285386290121 = (1863414950140957299397911826032868828788791723683157680707015625 : Int) * 190142561607986296529569025574405946722354855105377657278285386290121 := rfl
  have hBridge19 : (q11EdgeS001G003082F04LogP2 * (q11EdgeS001G003082F04LogY ^ 2)) = q11EdgeS001G003082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 2 q11EdgeS001G003082F04LogP2 q11EdgeS001G003082F04LogP3 q11EdgeS001G003082F04LogP2_exact hBridge19
theorem q11EdgeS001G003082F04LogP4_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F04LogP4 := by
  have hBridge1 : q11EdgeS001G003082F04LogP4 = N3.frac (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625) (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361) := rfl
  have hBridge2 : q11EdgeS001G003082F04LogP3 = N3.frac (1863414950140957299397911826032868828788791723683157680707015625) (190142561607986296529569025574405946722354855105377657278285386290121) := rfl
  have hBridge3 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt4 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge8 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge10 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge9.trans hBridge8
  have hInt11 : (190142561607986296529569025574405946722354855105377657278285386290121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1863414950140957299397911826032868828788791723683157680707015625 : Int) * (1230561127220792731225 : Int) * (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 : Int) = (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625 : Int) * 190142561607986296529569025574405946722354855105377657278285386290121 * 57503345651124440868441 := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogP3 * (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625) (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625 : Int) * 10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 = (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625 : Int) * 10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 := rfl
  have hBridge19 : (q11EdgeS001G003082F04LogP3 * (q11EdgeS001G003082F04LogY ^ 2)) = q11EdgeS001G003082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 3 q11EdgeS001G003082F04LogP3 q11EdgeS001G003082F04LogP4 q11EdgeS001G003082F04LogP3_exact hBridge19
theorem q11EdgeS001G003082F04LogP5_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F04LogP5 := by
  have hBridge1 : q11EdgeS001G003082F04LogP5 = N3.frac (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625) (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201) := rfl
  have hBridge2 : q11EdgeS001G003082F04LogP4 = N3.frac (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625) (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361) := rfl
  have hBridge3 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt4 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge8 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge10 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge9.trans hBridge8
  have hInt11 : (10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2293046001525533699453089958959800005129029753794263339829211205162247843862500390625 : Int) * (1230561127220792731225 : Int) * (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 : Int) = (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625 : Int) * 10933833443134259876905283579809690887343394976675358071043746382703872327495152812418971361 * 57503345651124440868441 := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogP4 * (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625) (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625 : Int) * 628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 = (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625 : Int) * 628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 := rfl
  have hBridge19 : (q11EdgeS001G003082F04LogP4 * (q11EdgeS001G003082F04LogY ^ 2)) = q11EdgeS001G003082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 4 q11EdgeS001G003082F04LogP4 q11EdgeS001G003082F04LogP5 q11EdgeS001G003082F04LogP4_exact hBridge19
theorem q11EdgeS001G003082F04LogP6_exact : (q11EdgeS001G003082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F04LogP6 := by
  have hBridge1 : q11EdgeS001G003082F04LogP6 = N3.frac (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625) (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641) := rfl
  have hBridge2 : q11EdgeS001G003082F04LogP5 = N3.frac (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625) (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201) := rfl
  have hBridge3 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hInt4 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge8 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge10 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge9.trans hBridge8
  have hInt11 : (628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2821733272406392357976861765607981262810542037357808709469542837683265791621905034432209048978723134765625 : Int) * (1230561127220792731225 : Int) * (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 : Int) = (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625 : Int) * 628732003772373414230798110366013175142545037743108973939703921083887020799293465413759960379648321377106747718201 * 57503345651124440868441 := rfl
  have hBridge15 : (q11EdgeS001G003082F04LogP5 * (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625) (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625 : Int) * 36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 = (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625 : Int) * 36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 := rfl
  have hBridge19 : (q11EdgeS001G003082F04LogP5 * (q11EdgeS001G003082F04LogY ^ 2)) = q11EdgeS001G003082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04LogY ^ 2) 5 q11EdgeS001G003082F04LogP5 q11EdgeS001G003082F04LogP6 q11EdgeS001G003082F04LogP5_exact hBridge19
def q11EdgeS001G003082F04LogPositive : QI := ⟨((2124363849175 : Rat) / 549755813888), ((4248727698415 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082F04LogPositive_exact : logPos q11EdgeS001G003082F04LogArgument q11EdgeS001G003082F04LogK = q11EdgeS001G003082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082F04LogArgument q11EdgeS001G003082F04LogK q11EdgeS001G003082F04LogDown q11EdgeS001G003082F04LogUp q11EdgeS001G003082F04LogY q11EdgeS001G003082F04LogH0 q11EdgeS001G003082F04LogP6 q11EdgeS001G003082F04LogPositive
    q11EdgeS001G003082F04LogDown_exact q11EdgeS001G003082F04LogUp_exact q11EdgeS001G003082F04LogY_exact q11EdgeS001G003082F04LogH0_exact q11EdgeS001G003082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04LogDown = N3.frac (102359598757) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G003082F04LogUp = N3.frac (818876790057) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082F04LogY = N3.frac (-35079354715) (239798552229) := rfl
  have hBridge7 : q11EdgeS001G003082F04LogH0 = N3.frac (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252) (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477) := rfl
  have hBridge8 : q11EdgeS001G003082F04LogP6 = N3.frac (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625) (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102359598757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102359598756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239798552229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239798552228 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35079354715 : Int) * 1 < (0 : Int) * 239798552229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35079354714 rfl
  have hBridge16 : q11EdgeS001G003082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082F04LogY) = N3.frac (35079354715) (239798552229) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35079354715) (239798552229))
  have hInt18 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35079354715 : Int) * (48762205919889251171888914975609023890747584772682832240941429207148384788138161259782407864644624145698870057304252 : Int) * (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) = (-1710546718149667915374420685005864522218443932770473714370822740696619403622408683259778349200674477824824504314868232585748180 : Int) * 239798552229 * 48412364290472752895771454498183014485975967906219390993357201923459300601545596836859516949232920746037219574301477 := rfl
  have hBridge22 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0) = N3.frac (-1710546718149667915374420685005864522218443932770473714370822740696619403622408683259778349200674477824824504314868232585748180) (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1710546718149667915374420685005864522218443932770473714370822740696619403622408683259778349200674477824824504314868232585748180 : Int) * (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) = (-3421093436299335830748841370011729044436887865540947428741645481393238807244817366519556698401348955649649008629736465171496360 : Int) * 1 * 11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) = N3.frac (-3421093436299335830748841370011729044436887865540947428741645481393238807244817366519556698401348955649649008629736465171496360) (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8669723314623060370889893300510831091075145857501987284016417776487328013888058549300106698820931119593454005874734423997923225602263427210282404789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35079354715 : Int) * (3472315276408826378039258751076446487541885752646465283926162774059170505663023722667685107500720842772332458697371093994140625 : Int) * (8669723314623060370889893300510831091075145857501987284016417776487328013888058549300106698820931119593454005874734423997923225602263427210282404789 : Int) = (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * 239798552229 * 36154193734846864319722670265725122477904256945062422410278453410067139116764490269153245042050287296830458821538502675635865027582194641 := rfl
  have hBridge32 : ((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) = N3.frac (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875) (8669723314623060370889893300510831091075145857501987284016417776487328013888058549300106698820931119593454005874734423997923225602263427210282404789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239798552229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35079354715 : Int) * (-35079354715 : Int) * (57503345651124440868441 : Int) = (1230561127220792731225 : Int) * 239798552229 * 239798552229 := rfl
  have hBridge37 : (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) = N3.frac (1230561127220792731225) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082F04LogY ^ 2) = (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogY) := pow_two q11EdgeS001G003082F04LogY
  have hBridge39 : (q11EdgeS001G003082F04LogY ^ 2) = N3.frac (1230561127220792731225) (57503345651124440868441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57503345651124440868441 - (1230561127220792731225 : Int) * 1) * (57503345651124440868441 : Int) = (56272784523903648137216 : Int) * 1 * 57503345651124440868441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2)) = N3.frac (56272784523903648137216) (57503345651124440868441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8669723314623060370889893300510831091075145857501987284016417776487328013888058549300106698820931119593454005874734423997923225602263427210282404789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57503345651124440868441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8484192814198580763888584926986461149700096500462827975625225591921483642847858217618386032754691437969360801385721132593993803039644255686978699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56272784523903648137216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * 57503345651124440868441 * (8484192814198580763888584926986461149700096500462827975625225591921483642847858217618386032754691437969360801385721132593993803039644255686978699264 : Int) = (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * 8669723314623060370889893300510831091075145857501987284016417776487328013888058549300106698820931119593454005874734423997923225602263427210282404789 * (56272784523903648137216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))) = N3.frac (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875) (8484192814198580763888584926986461149700096500462827975625225591921483642847858217618386032754691437969360801385721132593993803039644255686978699264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8484192814198580763888584926986461149700096500462827975625225591921483642847858217618386032754691437969360801385721132593993803039644255686978699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * (4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 : Int) = (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * 1 * 8484192814198580763888584926986461149700096500462827975625225591921483642847858217618386032754691437969360801385721132593993803039644255686978699264 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2)))) = N3.frac (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875) (4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G003082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G003082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G003082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818876790057 : Int) * 137438953472 - (102359598757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G003082F04LogUp - q11EdgeS001G003082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818876790056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102359598757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (818876790056 : Int) = (1 : Int) * 1099511627776 * (102359598757 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082F04LogUp - q11EdgeS001G003082F04LogDown) / q11EdgeS001G003082F04LogDown) = N3.frac (1) (818876790056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (326641423346645359409710519688978754263453715267818877061571185288977120249642541378307862261055620361820390853350263604868761417026303843948679921664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3421093436299335830748841370011729044436887865540947428741645481393238807244817366519556698401348955649649008629736465171496360 : Int) * 4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 - (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * 11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233) * (326641423346645359409710519688978754263453715267818877061571185288977120249642541378307862261055620361820390853350263604868761417026303843948679921664 : Int) = (-96257226897885914824634567537456932411509778232889142631866870453331240023820254683238647384445768665227561530316998321926489579792044727776105626255 : Int) * 11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 * 4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) = N3.frac (-96257226897885914824634567537456932411509778232889142631866870453331240023820254683238647384445768665227561530316998321926489579792044727776105626255) (326641423346645359409710519688978754263453715267818877061571185288977120249642541378307862261055620361820390853350263604868761417026303843948679921664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (326641423346645359409710519688978754263453715267818877061571185288977120249642541378307862261055620361820390853350263604868761417026303843948679921664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (155754768060038261132102260441293122417189462312611998110566704411018905758687277497438365107086000615034289766955501367983227451813842699026432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-96257226897885914824634567537456932411509778232889142631866870453331240023820254683238647384445768665227561530316998321926489579792044727776105626255 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 326641423346645359409710519688978754263453715267818877061571185288977120249642541378307862261055620361820390853350263604868761417026303843948679921664) * (155754768060038261132102260441293122417189462312611998110566704411018905758687277497438365107086000615034289766955501367983227451813842699026432000000000000000000000 : Int) = (601866847507001134095387001532015251018579585801273939546720504328856650605387630295240428303893052725960912429784107111194871926248545112498803213050525386786013989 : Int) * 326641423346645359409710519688978754263453715267818877061571185288977120249642541378307862261055620361820390853350263604868761417026303843948679921664 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogK : Rat) * L2.lo)) = N3.frac (601866847507001134095387001532015251018579585801273939546720504328856650605387630295240428303893052725960912429784107111194871926248545112498803213050525386786013989) (155754768060038261132102260441293122417189462312611998110566704411018905758687277497438365107086000615034289766955501367983227451813842699026432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3421093436299335830748841370011729044436887865540947428741645481393238807244817366519556698401348955649649008629736465171496360 : Int) * 4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 + (121806579263458491872087843924678554418197638737090105685779051820050042566819125426919511953940693561804394306553167444208065115966796875 : Int) * 11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233) * (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 : Int) = (-32085742293042567206020653263051801482369760284162235422118331392573755347844182709316167356233387941440231573933040532905767264461334233305739635835 : Int) * 11609214866838304962378062124729836584815971727998378405053139177495954355655542921208634067486341287004823842866073878576342233 * 4242096407099290381944292463493230574850048250231413987812612795960741821423929108809193016377345718984680400692860566296996901519822127843489349632 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) = N3.frac (-32085742293042567206020653263051801482369760284162235422118331392573755347844182709316167356233387941440231573933040532905767264461334233305739635835) (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818876790056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32085742293042567206020653263051801482369760284162235422118331392573755347844182709316167356233387941440231573933040532905767264461334233305739635835 : Int) * 818876790056 + (1 : Int) * 108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888) * (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 : Int) = (-32085742292909604010859833223762499383133571161583011612117761678465126350752232140969902530932813573139737459921359817707498383884253526825636670587 : Int) * 108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 * 818876790056 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogUp - q11EdgeS001G003082F04LogDown) / q11EdgeS001G003082F04LogDown)) = N3.frac (-32085742292909604010859833223762499383133571161583011612117761678465126350752232140969902530932813573139737459921359817707498383884253526825636670587) (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51918256020012753710700753480431040805729820770870666036855568137006301919562425832479455035695333538344763255651833789327742483937947566342144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32085742292909604010859833223762499383133571161583011612117761678465126350752232140969902530932813573139737459921359817707498383884253526825636670587 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888) * (51918256020012753710700753480431040805729820770870666036855568137006301919562425832479455035695333538344763255651833789327742483937947566342144000000000000000000000 : Int) = (200622282505378650850363406728604341208566593072984572281738647906591599268010912739592688435158905427365712443680103999365403624079286989958365494227646706742088777 : Int) * 108880474448881786469903506562992918087817905089272959020523728429659040083214180459435954087018540120606796951116754534956253805675434614649559973888 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogUp - q11EdgeS001G003082F04LogDown) / q11EdgeS001G003082F04LogDown)) + ((q11EdgeS001G003082F04LogK : Rat) * L2.hi)) = N3.frac (200622282505378650850363406728604341208566593072984572281738647906591599268010912739592688435158905427365712443680103999365403624079286989958365494227646706742088777) (51918256020012753710700753480431040805729820770870666036855568137006301919562425832479455035695333538344763255651833789327742483937947566342144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (155754768060038261132102260441293122417189462312611998110566704411018905758687277497438365107086000615034289766955501367983227451813842699026432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248727698350 : Int) * 155754768060038261132102260441293122417189462312611998110566704411018905758687277497438365107086000615034289766955501367983227451813842699026432000000000000000000000 ≤ (601866847507001134095387001532015251018579585801273939546720504328856650605387630295240428303893052725960912429784107111194871926248545112498803213050525386786013989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67928672763913005570311119825509716424523616600258470763682473650092182256041787280418531917754511538309700022956311223819034491803946460294894557102242036096958464 rfl
  have hInt115 : (601866847507001134095387001532015251018579585801273939546720504328856650605387630295240428303893052725960912429784107111194871926248545112498803213050525386786013989 : Int) * 1099511627776 < ((4248727698350 : Int)+1) * 155754768060038261132102260441293122417189462312611998110566704411018905758687277497438365107086000615034289766955501367983227451813842699026432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87826095296125255561791140615783405992665845712353527346884230760926723502645490217019833189331489076724589743999190144164192960009896238731537442897757963903041535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogK : Rat) * L2.lo))) = N3.frac (4248727698350) 1099511627776 := root129_rdn_cert (4248727698350 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51918256020012753710700753480431040805729820770870666036855568137006301919562425832479455035695333538344763255651833789327742483937947566342144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248727698415 : Int)-1) * 51918256020012753710700753480431040805729820770870666036855568137006301919562425832479455035695333538344763255651833789327742483937947566342144000000000000000000000 < (200622282505378650850363406728604341208566593072984572281738647906591599268010912739592688435158905427365712443680103999365403624079286989958365494227646706742088777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47820875529985595305134271720192358025816874392994330702725136301713082816039543818741657173706622185316619118287129630503100874711761056430946431839745009571069951 rfl
  have hInt119 : (200622282505378650850363406728604341208566593072984572281738647906591599268010912739592688435158905427365712443680103999365403624079286989958365494227646706742088777 : Int) * 1099511627776 ≤ (4248727698415 : Int) * 51918256020012753710700753480431040805729820770870666036855568137006301919562425832479455035695333538344763255651833789327742483937947566342144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4097380490027158405566481760238682779912946377876335334130431835293219103522882013737797861988711353028144137364704158824641609226186509911197568160254990428930048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogUp - q11EdgeS001G003082F04LogDown) / q11EdgeS001G003082F04LogDown)) + ((q11EdgeS001G003082F04LogK : Rat) * L2.hi))) = N3.frac (4248727698415) 1099511627776 := root129_rup_cert (4248727698415 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082F04LogPositive.lo = N3.frac (2124363849175) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G003082F04LogPositive.hi = N3.frac (4248727698415) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248727698350 : Int) * 549755813888 = (2124363849175 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogK : Rat) * L2.lo))) = q11EdgeS001G003082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248727698415 : Int) * 1099511627776 = (4248727698415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082F04LogY * q11EdgeS001G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082F04LogY) * q11EdgeS001G003082F04LogP6) / ((1 : Rat) - (q11EdgeS001G003082F04LogY ^ 2))))) + ((q11EdgeS001G003082F04LogUp - q11EdgeS001G003082F04LogDown) / q11EdgeS001G003082F04LogDown)) + ((q11EdgeS001G003082F04LogK : Rat) * L2.hi))) = q11EdgeS001G003082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082F04LogValue : QI := ⟨((2124363849175 : Rat) / 549755813888), ((4248727698415 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082F04LogValue_exact : logI q11EdgeS001G003082F04LogArgument = q11EdgeS001G003082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082F04LogArgument q11EdgeS001G003082F04LogK q11EdgeS001G003082F04LogPositive q11EdgeS001G003082F04LogValue q11EdgeS001G003082F04LogK_exact q11EdgeS001G003082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04LogArgument = N3.frac (4665152147838199084410381134924692337575721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (4665152147838199084410381134924692337575721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4665152147838199084410381134924692337575720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F04LogPositive.lo = N3.frac (2124363849175) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082F04LogPositive.hi = N3.frac (4248727698415) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082F04LogValue.lo = N3.frac (2124363849175) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082F04LogValue.hi = N3.frac (4248727698415) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124363849175 : Int) * 549755813888 = (2124363849175 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082F04LogPositive.lo = q11EdgeS001G003082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248727698415 : Int) * 1099511627776 = (4248727698415 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082F04LogPositive.hi = q11EdgeS001G003082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082F04AtanMagnitude : Rat := ((2159764258650797226061 : Rat) / 23885034912500000000)
def q11EdgeS001G003082F04AtanReduced : Rat := ((23885034912500000000 : Rat) / 2159764258650797226061)
def q11EdgeS001G003082F04AtanRatio : Rat := ((23885034912500000000 : Rat) / 2159764258650797226061)
def q11EdgeS001G003082F04AtanDown : Rat := ((12159601915 : Rat) / 1099511627776)
def q11EdgeS001G003082F04AtanUp : Rat := ((3039900479 : Rat) / 274877906944)
def q11EdgeS001G003082F04AtanIndex : Nat := 0
theorem q11EdgeS001G003082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082F04AtanArgument = q11EdgeS001G003082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082F04AtanArgument = N3.frac (2159764258650797226061) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (2159764258650797226061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159764258650797226061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082F04AtanMagnitude = N3.frac (2159764258650797226061) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2159764258650797226061 : Int) * 23885034912500000000 = (2159764258650797226061 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082F04AtanArgument = q11EdgeS001G003082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082F04AtanMagnitude = q11EdgeS001G003082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G003082F04AtanMagnitude = N3.frac (2159764258650797226061) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (2159764258650797226061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135879223738297226060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (2159764258650797226061 : Int) = (23885034912500000000 : Int) * 1 * (2159764258650797226061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082F04AtanMagnitude) = N3.frac (23885034912500000000) (2159764258650797226061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082F04AtanReduced = N3.frac (23885034912500000000) (2159764258650797226061) := rfl
  have hInt14 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 2159764258650797226061 = (23885034912500000000 : Int) * 2159764258650797226061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082F04AtanMagnitude) = q11EdgeS001G003082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082F04AtanIndex_exact : atIdx q11EdgeS001G003082F04AtanReduced = q11EdgeS001G003082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G003082F04AtanReduced = N3.frac (23885034912500000000) (2159764258650797226061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2159764258650797226061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2159764258650797226060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 2159764258650797226061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968683979350797226060 rfl
  have hBridge13 : q11EdgeS001G003082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082F04AtanIndex]
theorem q11EdgeS001G003082F04AtanRatio_exact : (q11EdgeS001G003082F04AtanReduced - (q11EdgeS001G003082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082F04AtanReduced * ((q11EdgeS001G003082F04AtanIndex : Rat) / 4)) = q11EdgeS001G003082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G003082F04AtanReduced = N3.frac (23885034912500000000) (2159764258650797226061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 2159764258650797226061) * (2159764258650797226061 : Int) = (23885034912500000000 : Int) * 2159764258650797226061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082F04AtanReduced - ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (2159764258650797226061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2159764258650797226061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082F04AtanReduced * ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082F04AtanReduced * ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (2159764258650797226061 : Int) = (23885034912500000000 : Int) * 2159764258650797226061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F04AtanReduced - ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F04AtanReduced * ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (2159764258650797226061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082F04AtanRatio = N3.frac (23885034912500000000) (2159764258650797226061) := rfl
  have hInt35 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2159764258650797226061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 2159764258650797226061 = (23885034912500000000 : Int) * 2159764258650797226061 := rfl
  have hBridge38 : ((q11EdgeS001G003082F04AtanReduced - ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082F04AtanReduced * ((q11EdgeS001G003082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082F04AtanDown_exact : rdn q11EdgeS001G003082F04AtanRatio = q11EdgeS001G003082F04AtanDown := by
  have hBridge1 : q11EdgeS001G003082F04AtanRatio = N3.frac (23885034912500000000) (2159764258650797226061) := rfl
  have hInt2 : 0 < (2159764258650797226061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12159601915 : Int) * 2159764258650797226061 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690675463311976493185 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((12159601915 : Int)+1) * 2159764258650797226061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1469088795338820732875 rfl
  have hBridge5 : (rdn q11EdgeS001G003082F04AtanRatio) = N3.frac (12159601915) 1099511627776 := root129_rdn_cert (12159601915 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12159601915 : Int) * 1099511627776 = (12159601915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082F04AtanRatio) = q11EdgeS001G003082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082F04AtanUp_exact : rup q11EdgeS001G003082F04AtanRatio = q11EdgeS001G003082F04AtanUp := by
  have hBridge1 : q11EdgeS001G003082F04AtanRatio = N3.frac (23885034912500000000) (2159764258650797226061) := rfl
  have hInt2 : 0 < (2159764258650797226061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12159601916 : Int)-1) * 2159764258650797226061 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690675463311976493184 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (12159601916 : Int) * 2159764258650797226061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469088795338820732876 rfl
  have hBridge5 : (rup q11EdgeS001G003082F04AtanRatio) = N3.frac (12159601916) 1099511627776 := root129_rup_cert (12159601916 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082F04AtanUp = N3.frac (3039900479) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12159601916 : Int) * 274877906944 = (3039900479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082F04AtanRatio) = q11EdgeS001G003082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082F04AtanH0 : Rat := ((1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G003082F04AtanH1 : Rat := ((493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G003082F04AtanH2 : Rat := ((1224318060690160817120842972869890699546696492388454206081775745113201190893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G003082F04AtanH3 : Rat := ((144674899966520114347480959740727726173426221710799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G003082F04AtanH4 : Rat := ((13296853312492339476762911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G003082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082F04AtanP1 : Rat := ((147855918731271667225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G003082F04AtanP2 : Rat := ((21861372703868411864644026386031139200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G003082F04AtanP3 : Rat := ((3232333345857208652433994015794064669544078162757097512015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G003082F04AtanP4 : Rat := ((477919616497442877075134637661840288862204971375170782359683865032315564000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G003082F04AtanP5 : Rat := ((70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G003082F04AtanP6 : Rat := ((10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G003082F04AtanH6_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 6 0 = q11EdgeS001G003082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082F04AtanH5_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 5 1 = q11EdgeS001G003082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-147855918731271667225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH6)) = q11EdgeS001G003082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F04AtanDown ^ 2) 5 0 q11EdgeS001G003082F04AtanH6 q11EdgeS001G003082F04AtanH5 q11EdgeS001G003082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23a357f39312fd34 : q11EdgeS001G003082F04AtanH4 = N3.frac (13296853312492339476762911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanH4_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 4 2 = q11EdgeS001G003082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH4 = N3.frac (13296853312492339476762911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23a357f39312fd34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-147855918731271667225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-147855918731271667225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH5) = N3.frac (-147855918731271667225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-147855918731271667225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296853312492339476762911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH5)) = N3.frac (13296853312492339476762911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296853312492339476762911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296853312492339476762911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH5)) = q11EdgeS001G003082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F04AtanDown ^ 2) 4 1 q11EdgeS001G003082F04AtanH5 q11EdgeS001G003082F04AtanH4 q11EdgeS001G003082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccbf4e40c79a165d : q11EdgeS001G003082F04AtanH3 = N3.frac (144674899966520114347480959740727726173426221710799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanH3_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 3 3 = q11EdgeS001G003082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH3 = N3.frac (144674899966520114347480959740727726173426221710799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccbf4e40c79a165d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F04AtanH4 = N3.frac (13296853312492339476762911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23a357f39312fd34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-147855918731271667225 : Int) * (13296853312492339476762911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1966018462753507811976956883470396073014291975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH4) = N3.frac (-1966018462753507811976956883470396073014291975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1966018462753507811976956883470396073014291975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144674899966520114347480959740727726173426221710799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH4)) = N3.frac (144674899966520114347480959740727726173426221710799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144674899966520114347480959740727726173426221710799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144674899966520114347480959740727726173426221710799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH4)) = q11EdgeS001G003082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F04AtanDown ^ 2) 3 2 q11EdgeS001G003082F04AtanH4 q11EdgeS001G003082F04AtanH3 q11EdgeS001G003082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f10fbfa4e3f2f22 : q11EdgeS001G003082F04AtanH2 = N3.frac (1224318060690160817120842972869890699546696492388454206081775745113201190893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanH2_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 2 4 = q11EdgeS001G003082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH2 = N3.frac (1224318060690160817120842972869890699546696492388454206081775745113201190893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f10fbfa4e3f2f22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F04AtanH3 = N3.frac (144674899966520114347480959740727726173426221710799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccbf4e40c79a165d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147855918731271667225 : Int) * (144674899966520114347480959740727726173426221710799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-21391040251904656076439028990366384349969629269946379299470476516862775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH3) = N3.frac (-21391040251904656076439028990366384349969629269946379299470476516862775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-21391040251904656076439028990366384349969629269946379299470476516862775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224318060690160817120842972869890699546696492388454206081775745113201190893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH3)) = N3.frac (1224318060690160817120842972869890699546696492388454206081775745113201190893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224318060690160817120842972869890699546696492388454206081775745113201190893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224318060690160817120842972869890699546696492388454206081775745113201190893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH3)) = q11EdgeS001G003082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F04AtanDown ^ 2) 2 3 q11EdgeS001G003082F04AtanH3 q11EdgeS001G003082F04AtanH2 q11EdgeS001G003082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75fe29db8e68f16c : q11EdgeS001G003082F04AtanH1 = N3.frac (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanH1_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 1 5 = q11EdgeS001G003082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH1 = N3.frac (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75fe29db8e68f16c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F04AtanH2 = N3.frac (1224318060690160817120842972869890699546696492388454206081775745113201190893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f10fbfa4e3f2f22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147855918731271667225 : Int) * (1224318060690160817120842972869890699546696492388454206081775745113201190893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-36204534336526510127520997915370789801825881722101840994229313097166051963135007199035919316385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH2) = N3.frac (-36204534336526510127520997915370789801825881722101840994229313097166051963135007199035919316385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-36204534336526510127520997915370789801825881722101840994229313097166051963135007199035919316385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH2)) = N3.frac (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH2)) = q11EdgeS001G003082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F04AtanDown ^ 2) 1 4 q11EdgeS001G003082F04AtanH2 q11EdgeS001G003082F04AtanH1 q11EdgeS001G003082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0cb5b86082768b0 : q11EdgeS001G003082F04AtanH0 = N3.frac (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanH0_exact : hsum (-q11EdgeS001G003082F04AtanDown ^ 2) 0 6 = q11EdgeS001G003082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge8 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (-147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082F04AtanH0 = N3.frac (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0cb5b86082768b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082F04AtanH1 = N3.frac (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75fe29db8e68f16c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-147855918731271667225 : Int) * (493376800763393702523122493127251167683422918782664688016772382093835590603364832048105206163032671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-72948680157567152346358758040927886876467994512035048745878453785690442006826569866953559844564458747740224484314907975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH1) = N3.frac (-72948680157567152346358758040927886876467994512035048745878453785690442006826569866953559844564458747740224484314907975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-72948680157567152346358758040927886876467994512035048745878453785690442006826569866953559844564458747740224484314907975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH1)) = N3.frac (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082F04AtanDown ^ 2)) * q11EdgeS001G003082F04AtanH1)) = q11EdgeS001G003082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082F04AtanDown ^ 2) 0 5 q11EdgeS001G003082F04AtanH1 q11EdgeS001G003082F04AtanH0 q11EdgeS001G003082F04AtanH1_exact hBridge33
theorem q11EdgeS001G003082F04AtanP0_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f83e47fd4becc02 : q11EdgeS001G003082F04AtanP1 = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanP1_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP1 = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f83e47fd4becc02
  have hBridge2 : q11EdgeS001G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge10 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (147855918731271667225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04AtanP0 * (q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147855918731271667225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (147855918731271667225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F04AtanP0 * (q11EdgeS001G003082F04AtanDown ^ 2)) = q11EdgeS001G003082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04AtanDown ^ 2) 0 q11EdgeS001G003082F04AtanP0 q11EdgeS001G003082F04AtanP1 q11EdgeS001G003082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1a2b0918a6d6448 : q11EdgeS001G003082F04AtanP2 = N3.frac (21861372703868411864644026386031139200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanP2_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP2 = N3.frac (21861372703868411864644026386031139200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1a2b0918a6d6448
  have hBridge2 : q11EdgeS001G003082F04AtanP1 = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f83e47fd4becc02
  have hBridge3 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge10 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147855918731271667225 : Int) * (147855918731271667225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21861372703868411864644026386031139200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04AtanP1 * (q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (21861372703868411864644026386031139200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21861372703868411864644026386031139200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21861372703868411864644026386031139200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F04AtanP1 * (q11EdgeS001G003082F04AtanDown ^ 2)) = q11EdgeS001G003082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04AtanDown ^ 2) 1 q11EdgeS001G003082F04AtanP1 q11EdgeS001G003082F04AtanP2 q11EdgeS001G003082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_933a7f56805f0506 : q11EdgeS001G003082F04AtanP3 = N3.frac (3232333345857208652433994015794064669544078162757097512015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanP3_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP3 = N3.frac (3232333345857208652433994015794064669544078162757097512015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_933a7f56805f0506
  have hBridge2 : q11EdgeS001G003082F04AtanP2 = N3.frac (21861372703868411864644026386031139200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1a2b0918a6d6448
  have hBridge3 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge10 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21861372703868411864644026386031139200625 : Int) * (147855918731271667225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3232333345857208652433994015794064669544078162757097512015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04AtanP2 * (q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (3232333345857208652433994015794064669544078162757097512015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3232333345857208652433994015794064669544078162757097512015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3232333345857208652433994015794064669544078162757097512015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F04AtanP2 * (q11EdgeS001G003082F04AtanDown ^ 2)) = q11EdgeS001G003082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04AtanDown ^ 2) 2 q11EdgeS001G003082F04AtanP2 q11EdgeS001G003082F04AtanP3 q11EdgeS001G003082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6abbfda9d5572eac : q11EdgeS001G003082F04AtanP4 = N3.frac (477919616497442877075134637661840288862204971375170782359683865032315564000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanP4_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP4 = N3.frac (477919616497442877075134637661840288862204971375170782359683865032315564000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6abbfda9d5572eac
  have hBridge2 : q11EdgeS001G003082F04AtanP3 = N3.frac (3232333345857208652433994015794064669544078162757097512015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_933a7f56805f0506
  have hBridge3 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge10 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3232333345857208652433994015794064669544078162757097512015625 : Int) * (147855918731271667225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (477919616497442877075134637661840288862204971375170782359683865032315564000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04AtanP3 * (q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (477919616497442877075134637661840288862204971375170782359683865032315564000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477919616497442877075134637661840288862204971375170782359683865032315564000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (477919616497442877075134637661840288862204971375170782359683865032315564000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F04AtanP3 * (q11EdgeS001G003082F04AtanDown ^ 2)) = q11EdgeS001G003082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04AtanDown ^ 2) 3 q11EdgeS001G003082F04AtanP3 q11EdgeS001G003082F04AtanP4 q11EdgeS001G003082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cbbfbac1fbc31fe5 : q11EdgeS001G003082F04AtanP5 = N3.frac (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanP5_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP5 = N3.frac (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cbbfbac1fbc31fe5
  have hBridge2 : q11EdgeS001G003082F04AtanP4 = N3.frac (477919616497442877075134637661840288862204971375170782359683865032315564000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6abbfda9d5572eac
  have hBridge3 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge10 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477919616497442877075134637661840288862204971375170782359683865032315564000390625 : Int) * (147855918731271667225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04AtanP4 * (q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F04AtanP4 * (q11EdgeS001G003082F04AtanDown ^ 2)) = q11EdgeS001G003082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04AtanDown ^ 2) 4 q11EdgeS001G003082F04AtanP4 q11EdgeS001G003082F04AtanP5 q11EdgeS001G003082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2e6fa1170b407c80 : q11EdgeS001G003082F04AtanP6 = N3.frac (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanP6_exact : (q11EdgeS001G003082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G003082F04AtanP6 = N3.frac (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2e6fa1170b407c80
  have hBridge2 : q11EdgeS001G003082F04AtanP5 = N3.frac (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cbbfbac1fbc31fe5
  have hBridge3 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12159601915 : Int) * (12159601915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (147855918731271667225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082F04AtanDown ^ 2) = (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanDown) := pow_two q11EdgeS001G003082F04AtanDown
  have hBridge10 : (q11EdgeS001G003082F04AtanDown ^ 2) = N3.frac (147855918731271667225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70663243976926435998122854493023207553426715344779826139773803039414756987078789206850592895009765625 : Int) * (147855918731271667225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082F04AtanP5 * (q11EdgeS001G003082F04AtanDown ^ 2)) = N3.frac (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082F04AtanP5 * (q11EdgeS001G003082F04AtanDown ^ 2)) = q11EdgeS001G003082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082F04AtanDown ^ 2) 5 q11EdgeS001G003082F04AtanP5 q11EdgeS001G003082F04AtanP6 q11EdgeS001G003082F04AtanP5_exact hBridge19
def q11EdgeS001G003082F04AtanSeries : QI := ⟨((341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Rat) / (9009 * 2 ^ 520)), ((341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G003082F04AtanShifted : QI := ⟨((341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Rat) / (9009 * 2 ^ 520)), ((341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G003082F04AtanPositive : QI := ⟨((4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G003082F04AtanValue : QI := ⟨((1714949719947 : Rat) / 1099511627776), ((1714949719949 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_619b9ec0498989db : q11EdgeS001G003082F04AtanSeries.lo = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19ee971cfdf9036a : q11EdgeS001G003082F04AtanSeries.hi = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanSeries_exact : atser q11EdgeS001G003082F04AtanRatio = q11EdgeS001G003082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082F04AtanRatio q11EdgeS001G003082F04AtanDown q11EdgeS001G003082F04AtanUp q11EdgeS001G003082F04AtanH0 q11EdgeS001G003082F04AtanP6 q11EdgeS001G003082F04AtanSeries
    q11EdgeS001G003082F04AtanDown_exact q11EdgeS001G003082F04AtanUp_exact q11EdgeS001G003082F04AtanH0_exact q11EdgeS001G003082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04AtanDown = N3.frac (12159601915) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082F04AtanUp = N3.frac (3039900479) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G003082F04AtanH0 = N3.frac (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0cb5b86082768b0
  have hBridge7 : q11EdgeS001G003082F04AtanP6 = N3.frac (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2e6fa1170b407c80
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12159601915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159601915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (12159601915 : Int) * (1789426216834070085479205627440046301023609646436139859342901055628883111615664121308477276263290952726333157952629698001593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (21758710452966763848637162440098763549615350317017359158873770317680488613312988193459352594185096712973295138368793555106041915850595 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanH0) = N3.frac (21758710452966763848637162440098763549615350317017359158873770317680488613312988193459352594185096712973295138368793555106041915850595) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12159601915 : Int) * (10447978858740457247504635211370927723605604161238675093809286122521883910083050246716710267063914973262749441250244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) = N3.frac (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) / (13 : Rat)) = N3.frac (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((21758710452966763848637162440098763549615350317017359158873770317680488613312988193459352594185096712973295138368793555106041915850595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanH0) - ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) / (13 : Rat))) = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((21758710452966763848637162440098763549615350317017359158873770317680488613312988193459352594185096712973295138368793555106041915850595 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (127043263738619978434732991287562362523281295063729762442746200180200024222453545589017732625890541936282901903991648646561279296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (341960669285433174780321536663980749859904170439468007548647773296244173513910653261892995323935319912098161596574368993923915909828070187721985653907669805735 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanH0) + ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) / (13 : Rat))) = N3.frac (341960669285433174780321536663980749859904170439468007548647773296244173513910653261892995323935319912098161596574368993923915909828070187721985653907669805735) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3039900479 : Int) * 1099511627776 - (12159601915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G003082F04AtanUp - q11EdgeS001G003082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((341960669285433174780321536663980749859904170439468007548647773296244173513910653261892995323935319912098161596574368993923915909828070187721985653907669805735 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanH0) + ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F04AtanUp - q11EdgeS001G003082F04AtanDown)) = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082F04AtanSeries.lo = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_619b9ec0498989db
  have hBridge52 : q11EdgeS001G003082F04AtanSeries.hi = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19ee971cfdf9036a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanH0) - ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) / (13 : Rat))) = q11EdgeS001G003082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanH0) + ((q11EdgeS001G003082F04AtanDown * q11EdgeS001G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G003082F04AtanUp - q11EdgeS001G003082F04AtanDown)) = q11EdgeS001G003082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_24acd19b15901406 : q11EdgeS001G003082F04AtanShifted.lo = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_868974b8f387efc7 : q11EdgeS001G003082F04AtanShifted.hi = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanShifted_exact : atanS q11EdgeS001G003082F04AtanReduced = q11EdgeS001G003082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082F04AtanReduced q11EdgeS001G003082F04AtanRatio q11EdgeS001G003082F04AtanIndex q11EdgeS001G003082F04AtanSeries q11EdgeS001G003082F04AtanShifted
    q11EdgeS001G003082F04AtanIndex_exact q11EdgeS001G003082F04AtanRatio_exact q11EdgeS001G003082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04AtanSeries.lo = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_619b9ec0498989db
  have hBridge5 : q11EdgeS001G003082F04AtanSeries.hi = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19ee971cfdf9036a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082F04AtanSeries.lo) = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082F04AtanSeries.hi) = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082F04AtanShifted.lo = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24acd19b15901406
  have hBridge17 : q11EdgeS001G003082F04AtanShifted.hi = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_868974b8f387efc7
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082F04AtanSeries.lo) = q11EdgeS001G003082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082F04AtanSeries.hi) = q11EdgeS001G003082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91c3887c14f09bc9 : q11EdgeS001G003082F04AtanPositive.lo = N3.frac (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7fc0056db1873a2 : q11EdgeS001G003082F04AtanPositive.hi = N3.frac (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082F04AtanPositive_exact : atanP q11EdgeS001G003082F04AtanMagnitude = q11EdgeS001G003082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082F04AtanMagnitude q11EdgeS001G003082F04AtanReduced q11EdgeS001G003082F04AtanShifted q11EdgeS001G003082F04AtanPositive
    q11EdgeS001G003082F04AtanReduced_exact q11EdgeS001G003082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04AtanMagnitude = N3.frac (2159764258650797226061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (2159764258650797226061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135879223738297226060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082F04AtanShifted.lo = N3.frac (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24acd19b15901406
  have hBridge24 : q11EdgeS001G003082F04AtanShifted.hi = N3.frac (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_868974b8f387efc7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (341960669313557007470118310676497559303110805687957128215916498394334318563175627256920263795599157594597160764753249816396668175493161000616693816232038001319 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F04AtanShifted.hi) = N3.frac (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (341960669285433174780321360582017208132614059899542082987213316028369215184459907615659545566701747591483975217996949509632792221726031255296961519974564336985 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F04AtanShifted.lo) = N3.frac (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082F04AtanPositive.lo = N3.frac (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91c3887c14f09bc9
  have hBridge46 : q11EdgeS001G003082F04AtanPositive.hi = N3.frac (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7fc0056db1873a2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082F04AtanShifted.hi) = q11EdgeS001G003082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082F04AtanShifted.lo) = q11EdgeS001G003082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082F04AtanValue_exact : atanI q11EdgeS001G003082F04AtanArgument = q11EdgeS001G003082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082F04AtanArgument q11EdgeS001G003082F04AtanMagnitude q11EdgeS001G003082F04AtanPositive q11EdgeS001G003082F04AtanValue
    q11EdgeS001G003082F04AtanMagnitude_exact q11EdgeS001G003082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04AtanArgument = N3.frac (2159764258650797226061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (2159764258650797226061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159764258650797226061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082F04AtanPositive.lo = N3.frac (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91c3887c14f09bc9
  have hBridge10 : q11EdgeS001G003082F04AtanPositive.hi = N3.frac (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7fc0056db1873a2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714949719947 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 793744046219902680458269755416702951748601396607071211143552890445808460758177850976200270726561554053027939383731103068332540046768047995719749471377700800112748749737951232 rfl
  have hInt13 : (4599662684937556366941123275107257704300247486011029292727619360308818635136564236918880740798484325537718784163503299983234820507461063608797244624735283788593166960345218057 : Int) * 1099511627776 < ((1714949719947 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2155253552433731530236612842455281124483371422673125857701944303071998476422793455518137755449845501124205874346787764903871286375420102606023921033891137599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G003082F04AtanPositive.lo) = N3.frac (1714949719947) 1099511627776 := root129_rdn_cert (1714949719947 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714949719949 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 793744062432206894006232513536255012997142250522981493068264900013905748896684337948068993174290680107328653525191027864816795273411566179603007830688786105878453218101428223 rfl
  have hInt17 : (4599662684940238464647384848459572844879106491608689903304692842718624190428865655499962809678276645640128484085450198493332327233447711917595158392643484221809519285039530999 : Int) * 1099511627776 ≤ (1714949719949 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2155253536221427316688650084335729063234830568757215575777232293503901188284286968546269033002116375069905160205327840107387031148776584422140662674580052294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G003082F04AtanPositive.hi) = N3.frac (1714949719949) 1099511627776 := root129_rup_cert (1714949719949 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082F04AtanValue.lo = N3.frac (1714949719947) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G003082F04AtanValue.hi = N3.frac (1714949719949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714949719947 : Int) * 1099511627776 = (1714949719947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082F04AtanPositive.lo) = q11EdgeS001G003082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714949719949 : Int) * 1099511627776 = (1714949719949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082F04AtanPositive.hi) = q11EdgeS001G003082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082F04 : EV := ⟨⟨((3603027599647 : Rat) / 549755813888), ((7206055199519 : Rat) / 1099511627776)⟩, ⟨((2124363849175 : Rat) / 1099511627776), ((4248727698415 : Rat) / 2199023255552)⟩, ⟨((1714949719947 : Rat) / 1099511627776), ((1714949719949 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G003082F04AtU_exact : edge q11EdgeS001G003082F04U q11EdgeS001G003082Y = q11EdgeS001G003082F04 := by
  refine q11Edge082_exact q11EdgeS001G003082F04U q11EdgeS001G003082Y q11EdgeS001G003082F04LogArgument q11EdgeS001G003082F04AtanArgument q11EdgeS001G003082F04LogValue q11EdgeS001G003082F04AtanValue q11EdgeS001G003082F04
    q11EdgeS001G003082F04LogArgument_exact q11EdgeS001G003082F04AtanArgument_exact q11EdgeS001G003082F04LogValue_exact q11EdgeS001G003082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082F04U = N3.frac (2159764258650797226061) (312848121442548445000) := rfl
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
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (2159764258650797226061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159764258650797226061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082F04LogValue.lo = N3.frac (2124363849175) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082F04LogValue.hi = N3.frac (4248727698415) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124363849175 : Int) * (1099511627776 : Int) = (2124363849175 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) = N3.frac (2124363849175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248727698415 : Int) * (2199023255552 : Int) = (4248727698415 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) = N3.frac (4248727698415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082F04AtanValue.lo = N3.frac (1714949719947) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G003082F04AtanValue.hi = N3.frac (1714949719949) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124363849175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024852221399 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024852221399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2159764258650797226061 : Int) * (1024852221399 : Int) * (343980147253960170027687608320000 : Int) = (2213439198176433939750923024679339 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) - (1 : Rat))) = N3.frac (2213439198176433939750923024679339) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (126463289431603003686649856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (1714949719947 : Int) * (126463289431603003686649856 : Int) = (15059424240483894356484375 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.lo) = N3.frac (15059424240483894356484375) (126463289431603003686649856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (126463289431603003686649856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2213439198176433939750923024679339 : Int) * 126463289431603003686649856 + (15059424240483894356484375 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (2254400832110550132400560524679339 : Int) * 343980147253960170027687608320000 * 126463289431603003686649856 := rfl
  have hBridge57 : ((q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.lo)) = N3.frac (2254400832110550132400560524679339) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248727698415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049704442863 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049704442863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2159764258650797226061 : Int) * (2049704442863 : Int) * (687960294507920340055375216640000 : Int) = (4426878396493252556314147869052643 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) - (1 : Rat))) = N3.frac (4426878396493252556314147869052643) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (1714949719949 : Int) * (2149875920337251062673047552 : Int) = (256010212088524766996640625 : Int) * 62569624288509689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.hi) = N3.frac (256010212088524766996640625) (2149875920337251062673047552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149875920337251062673047552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4426878396493252556314147869052643 : Int) * 2149875920337251062673047552 + (256010212088524766996640625 : Int) * 687960294507920340055375216640000) * (687960294507920340055375216640000 : Int) = (4508801664361580481753072869052643 : Int) * 687960294507920340055375216640000 * 2149875920337251062673047552 := rfl
  have hBridge77 : ((q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.hi)) = N3.frac (4508801664361580481753072869052643) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7206055199294 : Int) * 343980147253960170027687608320000 ≤ (2254400832110550132400560524679339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124445798986067074636831799640064 rfl
  have hInt80 : (2254400832110550132400560524679339 : Int) * 1099511627776 < ((7206055199294 : Int)+1) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219534348267893095390855808679935 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.lo))) = N3.frac (7206055199294) 1099511627776 := root129_rdn_cert (7206055199294 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687960294507920340055375216640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7206055199519 : Int)-1) * 687960294507920340055375216640000 < (4508801664361580481753072869052643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605417639364152428906326385491967 rfl
  have hInt84 : (4508801664361580481753072869052643 : Int) * 1099511627776 ≤ (7206055199519 : Int) * 687960294507920340055375216640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82542655143767911149048831148032 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.hi))) = N3.frac (7206055199519) 1099511627776 := root129_rup_cert (7206055199519 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082F04.g.lo = N3.frac (3603027599647) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7206055199294 : Int) * 549755813888 = (3603027599647 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.lo))) = q11EdgeS001G003082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082F04.g.hi = N3.frac (7206055199519) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7206055199519 : Int) * 1099511627776 = (7206055199519 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082F04AtanValue.hi))) = q11EdgeS001G003082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082F04.l.lo = N3.frac (2124363849175) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124363849175 : Int) * 1099511627776 = (2124363849175 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.lo) = q11EdgeS001G003082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082F04.l.hi = N3.frac (4248727698415) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248727698415 : Int) * 2199023255552 = (4248727698415 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082F04LogValue.hi) = q11EdgeS001G003082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082F04.a.lo = N3.frac (1714949719947) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714949719947 : Int) * 1099511627776 = (1714949719947 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G003082F04AtanValue.lo = q11EdgeS001G003082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082F04.a.hi = N3.frac (1714949719949) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714949719949 : Int) * 1099511627776 = (1714949719949 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G003082F04AtanValue.hi = q11EdgeS001G003082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082F04_exact : edge (q11EdgeS001G003082X + frequencyEdge 4) q11EdgeS001G003082Y = q11EdgeS001G003082F04 := by
  rw [q11EdgeS001G003082F04U_exact]
  exact q11EdgeS001G003082F04AtU_exact

end Li2Lean.P0.Q11Data
end
