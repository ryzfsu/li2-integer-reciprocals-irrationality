/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082E0U : Rat := ((11995208442300822172649 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082E0LogArgument : Rat := ((150307748867529152526493126585273264763677201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082E0AtanArgument : Rat := ((11995208442300822172649 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082E0U_exact : q11EdgeS003G035082X = q11EdgeS003G035082E0U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082E0U = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11995208442300822172649 : Int) * 5244950450726883005000 = (11995208442300822172649 : Int) * 5244950450726883005000 := rfl
  have hBridge6 : q11EdgeS003G035082X = q11EdgeS003G035082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G035082E0LogArgument_exact : q11EdgeS003G035082E0U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082E0LogArgument := by
  have hBridge1 : q11EdgeS003G035082E0U = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11995208442300822172649 : Int) * (11995208442300822172649 : Int) * (27509505230580133188872563402957830025000000 : Int) = (143885025574244916693890626585273264763677201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082E0U * q11EdgeS003G035082E0U) = N3.frac (143885025574244916693890626585273264763677201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0U ^ 2) = (q11EdgeS003G035082E0U * q11EdgeS003G035082E0U) := pow_two q11EdgeS003G035082E0U
  have hBridge8 : (q11EdgeS003G035082E0U ^ 2) = N3.frac (143885025574244916693890626585273264763677201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((143885025574244916693890626585273264763677201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (150307748867529152526493126585273264763677201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082E0U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (150307748867529152526493126585273264763677201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082E0LogArgument = N3.frac (150307748867529152526493126585273264763677201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150307748867529152526493126585273264763677201 : Int) * 27509505230580133188872563402957830025000000 = (150307748867529152526493126585273264763677201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082E0U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082E0AtanArgument_exact : q11EdgeS003G035082E0U / q11EdgeS003G035082Y = q11EdgeS003G035082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G035082E0U = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11995208442300822172649 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (11995208442300822172649 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082E0U / q11EdgeS003G035082Y) = N3.frac (11995208442300822172649) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082E0AtanArgument = N3.frac (11995208442300822172649) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11995208442300822172649 : Int) * 2534309233950000000000 = (11995208442300822172649 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082E0U / q11EdgeS003G035082Y) = q11EdgeS003G035082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082E0LogK : Int := 3
def q11EdgeS003G035082E0LogDown : Rat := ((93868189967 : Rat) / 137438953472)
def q11EdgeS003G035082E0LogUp : Rat := ((750945519737 : Rat) / 1099511627776)
def q11EdgeS003G035082E0LogY : Rat := ((-43570763505 : Rat) / 231307143439)
theorem q11EdgeS003G035082E0LogK_exact : logRed q11EdgeS003G035082E0LogArgument = q11EdgeS003G035082E0LogK := by
  have hBridge1 : q11EdgeS003G035082E0LogArgument = N3.frac (150307748867529152526493126585273264763677201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13586060972297758368365983231653845136837199 : Int) * 150307748867529152526493126585273264763677201 + (74232168976017816310358945781618465270787205 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082E0LogArgument.num = (150307748867529152526493126585273264763677201 : Int) ∧ q11EdgeS003G035082E0LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (-13586060972297758368365983231653845136837199) (74232168976017816310358945781618465270787205) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 150307748867529152526493126585273264763677201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (150307748867529152526493126585273264763677201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 150307748867529152526493126585273264763677201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110038020922320532755490253611831320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150307748867529152526493126585273264763677201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (150307748867529152526493126585273264763677201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082E0LogArgument / pow2z (2 : Int)) = N3.frac (150307748867529152526493126585273264763677201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (110038020922320532755490253611831320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110038020922320532755490253611831320099999999 rfl
  have hInt41 : (4 : Int) * 110038020922320532755490253611831320100000000 < (150307748867529152526493126585273264763677201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10771162913305326557518365308494513891031602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G035082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G035082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 150307748867529152526493126585273264763677201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G035082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G035082E0LogDown_exact : rdn (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK) = q11EdgeS003G035082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G035082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogArgument = N3.frac (150307748867529152526493126585273264763677201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220076041844641065510980507223662640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150307748867529152526493126585273264763677201 : Int) * 1 * (220076041844641065510980507223662640200000000 : Int) = (150307748867529152526493126585273264763677201 : Int) * 27509505230580133188872563402957830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK) = N3.frac (150307748867529152526493126585273264763677201) (220076041844641065510980507223662640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (220076041844641065510980507223662640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750945519736 : Int) * 220076041844641065510980507223662640200000000 ≤ (150307748867529152526493126585273264763677201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217529979026159164611184067569576243729534976 rfl
  have hInt18 : (150307748867529152526493126585273264763677201 : Int) * 1099511627776 < ((750945519736 : Int)+1) * 220076041844641065510980507223662640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546062818481900899796439654086396470465023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK)) = N3.frac (750945519736) 1099511627776 := root129_rdn_cert (750945519736 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082E0LogDown = N3.frac (93868189967) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750945519736 : Int) * 137438953472 = (93868189967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK)) = q11EdgeS003G035082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082E0LogUp_exact : rup (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK) = q11EdgeS003G035082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G035082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G035082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogArgument = N3.frac (150307748867529152526493126585273264763677201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220076041844641065510980507223662640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150307748867529152526493126585273264763677201 : Int) * 1 * (220076041844641065510980507223662640200000000 : Int) = (150307748867529152526493126585273264763677201 : Int) * 27509505230580133188872563402957830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK) = N3.frac (150307748867529152526493126585273264763677201) (220076041844641065510980507223662640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (220076041844641065510980507223662640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750945519737 : Int)-1) * 220076041844641065510980507223662640200000000 < (150307748867529152526493126585273264763677201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217529979026159164611184067569576243729534975 rfl
  have hInt18 : (150307748867529152526493126585273264763677201 : Int) * 1099511627776 ≤ (750945519737 : Int) * 220076041844641065510980507223662640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2546062818481900899796439654086396470465024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK)) = N3.frac (750945519737) 1099511627776 := root129_rup_cert (750945519737 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082E0LogUp = N3.frac (750945519737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750945519737 : Int) * 1099511627776 = (750945519737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082E0LogArgument / pow2z q11EdgeS003G035082E0LogK)) = q11EdgeS003G035082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082E0LogY_exact : logCoordinate q11EdgeS003G035082E0LogDown = q11EdgeS003G035082E0LogY := by
  have hBridge1 : q11EdgeS003G035082E0LogDown = N3.frac (93868189967) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((93868189967 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-43570763505 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082E0LogDown - (1 : Rat)) = N3.frac (-43570763505) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((93868189967 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (231307143439 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082E0LogDown + (1 : Rat)) = N3.frac (231307143439) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-43570763505 : Int) * 137438953472 * (231307143439 : Int) = (-43570763505 : Int) * 137438953472 * (231307143439 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082E0LogDown - (1 : Rat)) / (q11EdgeS003G035082E0LogDown + (1 : Rat))) = N3.frac (-43570763505) (231307143439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082E0LogDown = ((q11EdgeS003G035082E0LogDown - (1 : Rat)) / (q11EdgeS003G035082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082E0LogDown = N3.frac (-43570763505) (231307143439) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt23 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-43570763505 : Int) * 231307143439 = (-43570763505 : Int) * 231307143439 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082E0LogDown = q11EdgeS003G035082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082E0LogH0 : Rat := ((34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252 : Rat) / 33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277)
def q11EdgeS003G035082E0LogH1 : Rat := ((644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717 : Rat) / 1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911)
def q11EdgeS003G035082E0LogH2 : Rat := ((12100395464064758545154623613420806392168771544378687834551761512472672 : Rat) / 58965094793079761952231215292455287578863375338283521621213109080893985)
def q11EdgeS003G035082E0LogH3 : Rat := ((32382496249384391295377102217101095404278744951 : Rat) / 220417923248603655715852464726359693278683391757)
def q11EdgeS003G035082E0LogH4 : Rat := ((605618643556689087179156 : Rat) / 5296796465985101953925379)
def q11EdgeS003G035082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082E0LogP1 : Rat := ((1898411432408639885025 : Rat) / 53502994605910120746721)
def q11EdgeS003G035082E0LogP2 : Rat := ((3603965966699823882772237767233245219250625 : Rat) / 2862570431800047476829252788654021990632251841)
def q11EdgeS003G035082E0LogP3 : Rat := ((6841810193194601209707673039681544054148889011897206316659390625 : Rat) / 153156090371635745330470689071312435269775000878658497717436646963361)
def q11EdgeS003G035082E0LogP4 : Rat := ((12988570689130596067899990752435302296603636355186714860461959459012022127086562890625 : Rat) / 8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281)
def q11EdgeS003G035082E0LogP5 : Rat := ((24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625 : Rat) / 438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601)
def q11EdgeS003G035082E0LogP6 : Rat := ((46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625 : Rat) / 23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321)
theorem q11EdgeS003G035082E0LogH6_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 6 0 = q11EdgeS003G035082E0LogH6 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082E0LogH5_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 5 1 = q11EdgeS003G035082E0LogH5 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1898411432408639885025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53502994605910120746721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH6)) = q11EdgeS003G035082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 5 0 q11EdgeS003G035082E0LogH6 q11EdgeS003G035082E0LogH5 q11EdgeS003G035082E0LogH6_exact hBridge32
theorem q11EdgeS003G035082E0LogH4_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 4 2 = q11EdgeS003G035082E0LogH4 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH4 = N3.frac (605618643556689087179156) (5296796465985101953925379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (588532940665011328213931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1898411432408639885025 : Int) * (1 : Int) * (588532940665011328213931 : Int) = (1898411432408639885025 : Int) * 53502994605910120746721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH5) = N3.frac (1898411432408639885025) (588532940665011328213931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (588532940665011328213931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5296796465985101953925379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 588532940665011328213931 + (1898411432408639885025 : Int) * 9) * (5296796465985101953925379 : Int) = (605618643556689087179156 : Int) * 9 * 588532940665011328213931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH5)) = N3.frac (605618643556689087179156) (5296796465985101953925379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5296796465985101953925379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5296796465985101953925379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (605618643556689087179156 : Int) * 5296796465985101953925379 = (605618643556689087179156 : Int) * 5296796465985101953925379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH5)) = q11EdgeS003G035082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 4 1 q11EdgeS003G035082E0LogH5 q11EdgeS003G035082E0LogH4 q11EdgeS003G035082E0LogH5_exact hBridge32
theorem q11EdgeS003G035082E0LogH3_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 3 3 = q11EdgeS003G035082E0LogH3 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH3 = N3.frac (32382496249384391295377102217101095404278744951) (220417923248603655715852464726359693278683391757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E0LogH4 = N3.frac (605618643556689087179156) (5296796465985101953925379) := rfl
  have hInt19 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5296796465985101953925379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31488274749800522245121780675194241896954770251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1898411432408639885025 : Int) * (605618643556689087179156 : Int) * (31488274749800522245121780675194241896954770251 : Int) = (127745928511981292893617363129550501046282100 : Int) * 53502994605910120746721 * 5296796465985101953925379 := rfl
  have hBridge23 : ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH4) = N3.frac (127745928511981292893617363129550501046282100) (31488274749800522245121780675194241896954770251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31488274749800522245121780675194241896954770251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220417923248603655715852464726359693278683391757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31488274749800522245121780675194241896954770251 + (127745928511981292893617363129550501046282100 : Int) * 7) * (220417923248603655715852464726359693278683391757 : Int) = (32382496249384391295377102217101095404278744951 : Int) * 7 * 31488274749800522245121780675194241896954770251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH4)) = N3.frac (32382496249384391295377102217101095404278744951) (220417923248603655715852464726359693278683391757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220417923248603655715852464726359693278683391757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220417923248603655715852464726359693278683391757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32382496249384391295377102217101095404278744951 : Int) * 220417923248603655715852464726359693278683391757 = (32382496249384391295377102217101095404278744951 : Int) * 220417923248603655715852464726359693278683391757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH4)) = q11EdgeS003G035082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 3 2 q11EdgeS003G035082E0LogH4 q11EdgeS003G035082E0LogH3 q11EdgeS003G035082E0LogH4_exact hBridge32
theorem q11EdgeS003G035082E0LogH2_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 2 4 = q11EdgeS003G035082E0LogH2 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH2 = N3.frac (12100395464064758545154623613420806392168771544378687834551761512472672) (58965094793079761952231215292455287578863375338283521621213109080893985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E0LogH3 = N3.frac (32382496249384391295377102217101095404278744951) (220417923248603655715852464726359693278683391757) := rfl
  have hInt19 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (220417923248603655715852464726359693278683391757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11793018958615952390446243058491057515772675067656704324242621816178797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1898411432408639885025 : Int) * (32382496249384391295377102217101095404278744951 : Int) * (11793018958615952390446243058491057515772675067656704324242621816178797 : Int) = (61475301089761230941676110985949775279219295344396702061827939258775 : Int) * 53502994605910120746721 * 220417923248603655715852464726359693278683391757 := rfl
  have hBridge23 : ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH3) = N3.frac (61475301089761230941676110985949775279219295344396702061827939258775) (11793018958615952390446243058491057515772675067656704324242621816178797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11793018958615952390446243058491057515772675067656704324242621816178797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58965094793079761952231215292455287578863375338283521621213109080893985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11793018958615952390446243058491057515772675067656704324242621816178797 + (61475301089761230941676110985949775279219295344396702061827939258775 : Int) * 5) * (58965094793079761952231215292455287578863375338283521621213109080893985 : Int) = (12100395464064758545154623613420806392168771544378687834551761512472672 : Int) * 5 * 11793018958615952390446243058491057515772675067656704324242621816178797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH3)) = N3.frac (12100395464064758545154623613420806392168771544378687834551761512472672) (58965094793079761952231215292455287578863375338283521621213109080893985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58965094793079761952231215292455287578863375338283521621213109080893985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58965094793079761952231215292455287578863375338283521621213109080893985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12100395464064758545154623613420806392168771544378687834551761512472672 : Int) * 58965094793079761952231215292455287578863375338283521621213109080893985 = (12100395464064758545154623613420806392168771544378687834551761512472672 : Int) * 58965094793079761952231215292455287578863375338283521621213109080893985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH3)) = q11EdgeS003G035082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 2 3 q11EdgeS003G035082E0LogH3 q11EdgeS003G035082E0LogH2 q11EdgeS003G035082E0LogH3_exact hBridge32
theorem q11EdgeS003G035082E0LogH1_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 1 5 = q11EdgeS003G035082E0LogH1 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH1 = N3.frac (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717) (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E0LogH2 = N3.frac (12100395464064758545154623613420806392168771544378687834551761512472672) (58965094793079761952231215292455287578863375338283521621213109080893985) := rfl
  have hInt19 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58965094793079761952231215292455287578863375338283521621213109080893985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (630961829730225090233692656287221269385933080697010647719896584677331082276505636924487474637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1898411432408639885025 : Int) * (12100395464064758545154623613420806392168771544378687834551761512472672 : Int) * (630961829730225090233692656287221269385933080697010647719896584677331082276505636924487474637 : Int) = (4594305817129237404326736025284315829157459908856685637312557466557465831850871357906907360 : Int) * 53502994605910120746721 * 58965094793079761952231215292455287578863375338283521621213109080893985 := rfl
  have hBridge23 : ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH2) = N3.frac (4594305817129237404326736025284315829157459908856685637312557466557465831850871357906907360) (630961829730225090233692656287221269385933080697010647719896584677331082276505636924487474637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (630961829730225090233692656287221269385933080697010647719896584677331082276505636924487474637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 630961829730225090233692656287221269385933080697010647719896584677331082276505636924487474637 + (4594305817129237404326736025284315829157459908856685637312557466557465831850871357906907360 : Int) * 3) * (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 : Int) = (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717 : Int) * 3 * 630961829730225090233692656287221269385933080697010647719896584677331082276505636924487474637 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH2)) = N3.frac (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717) (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717 : Int) * 1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 = (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717 : Int) * 1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH2)) = q11EdgeS003G035082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 1 4 q11EdgeS003G035082E0LogH2 q11EdgeS003G035082E0LogH1 q11EdgeS003G035082E0LogH2_exact hBridge32
theorem q11EdgeS003G035082E0LogH0_exact : hsum (q11EdgeS003G035082E0LogY ^ 2) 0 6 = q11EdgeS003G035082E0LogH0 := by
  have hBridge1 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt2 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge6 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge8 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082E0LogH0 = N3.frac (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252) (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082E0LogH1 = N3.frac (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717) (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911) := rfl
  have hInt19 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1898411432408639885025 : Int) * (644744747181612802446672864363074216873405460423580704631834257077003479772058250998208196717 : Int) * (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) = (407996933011663981240362761485640643321344763559346498125129570567923848689953044136834216353056019243815820820975 : Int) * 53502994605910120746721 * 1892885489190675270701077968861663808157799242091031943159689754031993246829516910773462423911 := rfl
  have hBridge23 : ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH1) = N3.frac (407996933011663981240362761485640643321344763559346498125129570567923848689953044136834216353056019243815820820975) (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 + (407996933011663981240362761485640643321344763559346498125129570567923848689953044136834216353056019243815820820975 : Int) * 1) * (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) = (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252 : Int) * 1 * 33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH1)) = N3.frac (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252) (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252 : Int) * 33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 = (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252 : Int) * 33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082E0LogY ^ 2) * q11EdgeS003G035082E0LogH1)) = q11EdgeS003G035082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 0 5 q11EdgeS003G035082E0LogH1 q11EdgeS003G035082E0LogH0 q11EdgeS003G035082E0LogH1_exact hBridge32
theorem q11EdgeS003G035082E0LogP0_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082E0LogP0 := by
  have hBridge1 : q11EdgeS003G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082E0LogP1_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082E0LogP1 := by
  have hBridge1 : q11EdgeS003G035082E0LogP1 = N3.frac (1898411432408639885025) (53502994605910120746721) := rfl
  have hBridge2 : q11EdgeS003G035082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt4 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge8 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge10 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1898411432408639885025 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 1 * 53502994605910120746721 := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogP0 * (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1898411432408639885025 : Int) * 53502994605910120746721 = (1898411432408639885025 : Int) * 53502994605910120746721 := rfl
  have hBridge19 : (q11EdgeS003G035082E0LogP0 * (q11EdgeS003G035082E0LogY ^ 2)) = q11EdgeS003G035082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 0 q11EdgeS003G035082E0LogP0 q11EdgeS003G035082E0LogP1 q11EdgeS003G035082E0LogP0_exact hBridge19
theorem q11EdgeS003G035082E0LogP2_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082E0LogP2 := by
  have hBridge1 : q11EdgeS003G035082E0LogP2 = N3.frac (3603965966699823882772237767233245219250625) (2862570431800047476829252788654021990632251841) := rfl
  have hBridge2 : q11EdgeS003G035082E0LogP1 = N3.frac (1898411432408639885025) (53502994605910120746721) := rfl
  have hBridge3 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt4 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge8 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge10 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge9.trans hBridge8
  have hInt11 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2862570431800047476829252788654021990632251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1898411432408639885025 : Int) * (1898411432408639885025 : Int) * (2862570431800047476829252788654021990632251841 : Int) = (3603965966699823882772237767233245219250625 : Int) * 53502994605910120746721 * 53502994605910120746721 := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogP1 * (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (3603965966699823882772237767233245219250625) (2862570431800047476829252788654021990632251841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2862570431800047476829252788654021990632251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2862570431800047476829252788654021990632251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3603965966699823882772237767233245219250625 : Int) * 2862570431800047476829252788654021990632251841 = (3603965966699823882772237767233245219250625 : Int) * 2862570431800047476829252788654021990632251841 := rfl
  have hBridge19 : (q11EdgeS003G035082E0LogP1 * (q11EdgeS003G035082E0LogY ^ 2)) = q11EdgeS003G035082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 1 q11EdgeS003G035082E0LogP1 q11EdgeS003G035082E0LogP2 q11EdgeS003G035082E0LogP1_exact hBridge19
theorem q11EdgeS003G035082E0LogP3_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082E0LogP3 := by
  have hBridge1 : q11EdgeS003G035082E0LogP3 = N3.frac (6841810193194601209707673039681544054148889011897206316659390625) (153156090371635745330470689071312435269775000878658497717436646963361) := rfl
  have hBridge2 : q11EdgeS003G035082E0LogP2 = N3.frac (3603965966699823882772237767233245219250625) (2862570431800047476829252788654021990632251841) := rfl
  have hBridge3 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt4 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge8 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge10 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge9.trans hBridge8
  have hInt11 : (2862570431800047476829252788654021990632251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153156090371635745330470689071312435269775000878658497717436646963361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3603965966699823882772237767233245219250625 : Int) * (1898411432408639885025 : Int) * (153156090371635745330470689071312435269775000878658497717436646963361 : Int) = (6841810193194601209707673039681544054148889011897206316659390625 : Int) * 2862570431800047476829252788654021990632251841 * 53502994605910120746721 := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogP2 * (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (6841810193194601209707673039681544054148889011897206316659390625) (153156090371635745330470689071312435269775000878658497717436646963361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153156090371635745330470689071312435269775000878658497717436646963361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153156090371635745330470689071312435269775000878658497717436646963361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6841810193194601209707673039681544054148889011897206316659390625 : Int) * 153156090371635745330470689071312435269775000878658497717436646963361 = (6841810193194601209707673039681544054148889011897206316659390625 : Int) * 153156090371635745330470689071312435269775000878658497717436646963361 := rfl
  have hBridge19 : (q11EdgeS003G035082E0LogP2 * (q11EdgeS003G035082E0LogY ^ 2)) = q11EdgeS003G035082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 2 q11EdgeS003G035082E0LogP2 q11EdgeS003G035082E0LogP3 q11EdgeS003G035082E0LogP2_exact hBridge19
theorem q11EdgeS003G035082E0LogP4_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082E0LogP4 := by
  have hBridge1 : q11EdgeS003G035082E0LogP4 = N3.frac (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625) (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281) := rfl
  have hBridge2 : q11EdgeS003G035082E0LogP3 = N3.frac (6841810193194601209707673039681544054148889011897206316659390625) (153156090371635745330470689071312435269775000878658497717436646963361) := rfl
  have hBridge3 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt4 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge8 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge10 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge9.trans hBridge8
  have hInt11 : (153156090371635745330470689071312435269775000878658497717436646963361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6841810193194601209707673039681544054148889011897206316659390625 : Int) * (1898411432408639885025 : Int) * (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 : Int) = (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625 : Int) * 153156090371635745330470689071312435269775000878658497717436646963361 * 53502994605910120746721 := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogP3 * (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625) (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625 : Int) * 8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 = (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625 : Int) * 8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 := rfl
  have hBridge19 : (q11EdgeS003G035082E0LogP3 * (q11EdgeS003G035082E0LogY ^ 2)) = q11EdgeS003G035082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 3 q11EdgeS003G035082E0LogP3 q11EdgeS003G035082E0LogP4 q11EdgeS003G035082E0LogP3_exact hBridge19
theorem q11EdgeS003G035082E0LogP5_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082E0LogP5 := by
  have hBridge1 : q11EdgeS003G035082E0LogP5 = N3.frac (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625) (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601) := rfl
  have hBridge2 : q11EdgeS003G035082E0LogP4 = N3.frac (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625) (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281) := rfl
  have hBridge3 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt4 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge8 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge10 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge9.trans hBridge8
  have hInt11 : (8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12988570689130596067899990752435302296603636355186714860461959459012022127086562890625 : Int) * (1898411432408639885025 : Int) * (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 : Int) = (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625 : Int) * 8194309477015910262775229302431445056960169879181956463894760839965338730863709570447889281 * 53502994605910120746721 := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogP4 * (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625) (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625 : Int) * 438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 = (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625 : Int) * 438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 := rfl
  have hBridge19 : (q11EdgeS003G035082E0LogP4 * (q11EdgeS003G035082E0LogY ^ 2)) = q11EdgeS003G035082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 4 q11EdgeS003G035082E0LogP4 q11EdgeS003G035082E0LogP5 q11EdgeS003G035082E0LogP4_exact hBridge19
theorem q11EdgeS003G035082E0LogP6_exact : (q11EdgeS003G035082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082E0LogP6 := by
  have hBridge1 : q11EdgeS003G035082E0LogP6 = N3.frac (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625) (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321) := rfl
  have hBridge2 : q11EdgeS003G035082E0LogP5 = N3.frac (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625) (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601) := rfl
  have hBridge3 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hInt4 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge8 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge10 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge9.trans hBridge8
  have hInt11 : (438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24657651086893289749321002471513829034521923198692500393805677861095592263214971767254874622847431650390625 : Int) * (1898411432408639885025 : Int) * (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 : Int) = (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625 : Int) * 438420095747940429348511912930782037287404793461907392689902361077980398916027563403451669438516436151842051797601 * 53502994605910120746721 := rfl
  have hBridge15 : (q11EdgeS003G035082E0LogP5 * (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625) (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625 : Int) * 23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 = (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625 : Int) * 23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 := rfl
  have hBridge19 : (q11EdgeS003G035082E0LogP5 * (q11EdgeS003G035082E0LogY ^ 2)) = q11EdgeS003G035082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0LogY ^ 2) 5 q11EdgeS003G035082E0LogP5 q11EdgeS003G035082E0LogP6 q11EdgeS003G035082E0LogP5_exact hBridge19
def q11EdgeS003G035082E0LogPositive : QI := ⟨((933569628115 : Rat) / 549755813888), ((1867139257947 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082E0LogPositive_exact : logPos q11EdgeS003G035082E0LogArgument q11EdgeS003G035082E0LogK = q11EdgeS003G035082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082E0LogArgument q11EdgeS003G035082E0LogK q11EdgeS003G035082E0LogDown q11EdgeS003G035082E0LogUp q11EdgeS003G035082E0LogY q11EdgeS003G035082E0LogH0 q11EdgeS003G035082E0LogP6 q11EdgeS003G035082E0LogPositive
    q11EdgeS003G035082E0LogDown_exact q11EdgeS003G035082E0LogUp_exact q11EdgeS003G035082E0LogY_exact q11EdgeS003G035082E0LogH0_exact q11EdgeS003G035082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E0LogDown = N3.frac (93868189967) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G035082E0LogUp = N3.frac (750945519737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082E0LogY = N3.frac (-43570763505) (231307143439) := rfl
  have hBridge7 : q11EdgeS003G035082E0LogH0 = N3.frac (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252) (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277) := rfl
  have hBridge8 : q11EdgeS003G035082E0LogP6 = N3.frac (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625) (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (93868189967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93868189966 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (231307143439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231307143438 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-43570763505 : Int) * 1 < (0 : Int) * 231307143439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43570763504 rfl
  have hBridge16 : q11EdgeS003G035082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082E0LogY) = N3.frac (43570763505) (231307143439) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-43570763505) (231307143439))
  have hInt18 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-43570763505 : Int) * (34166344305603077041075780057155857514451513860126215735247611373572414565224075426202612763118821602935653809236252 : Int) * (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) = (-1488653707569835116157007983653733250687644030188788995251083367774071882013195587727356120914944762275794385854785120564583260 : Int) * 231307143439 * 33758347372591413059835417295670216871130169096566869237122481803004490716534122382065778546765765583691837988415277 := rfl
  have hBridge22 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0) = N3.frac (-1488653707569835116157007983653733250687644030188788995251083367774071882013195587727356120914944762275794385854785120564583260) (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1488653707569835116157007983653733250687644030188788995251083367774071882013195587727356120914944762275794385854785120564583260 : Int) * (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) = (-2977307415139670232314015967307466501375288060377577990502166735548143764026391175454712241829889524551588771709570241129166520 : Int) * 1 * 7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) = N3.frac (-2977307415139670232314015967307466501375288060377577990502166735548143764026391175454712241829889524551588771709570241129166520) (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5425722630680314782705243849295554915698131779091787478613014254219672597768188608004551334213379632454209787772420513367313504461846845996227667919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43570763505 : Int) * (46810366719701546329334045537228652907007093589388395652020784429267699820648346219488342841569905662691354473357170996337890625 : Int) * (5425722630680314782705243849295554915698131779091787478613014254219672597768188608004551334213379632454209787772420513367313504461846845996227667919 : Int) = (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * 231307143439 * 23456788017924655456214424402870354085165654982406077020011208397635831381160843059978226573326955868214048891808123062864286382476416321 := rfl
  have hBridge32 : ((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) = N3.frac (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625) (5425722630680314782705243849295554915698131779091787478613014254219672597768188608004551334213379632454209787772420513367313504461846845996227667919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (231307143439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-43570763505 : Int) * (-43570763505 : Int) * (53502994605910120746721 : Int) = (1898411432408639885025 : Int) * 231307143439 * 231307143439 := rfl
  have hBridge37 : (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) = N3.frac (1898411432408639885025) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082E0LogY ^ 2) = (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogY) := pow_two q11EdgeS003G035082E0LogY
  have hBridge39 : (q11EdgeS003G035082E0LogY ^ 2) = N3.frac (1898411432408639885025) (53502994605910120746721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53502994605910120746721 - (1898411432408639885025 : Int) * 1) * (53502994605910120746721 : Int) = (51604583173501480861696 : Int) * 1 * 53502994605910120746721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2)) = N3.frac (51604583173501480861696) (53502994605910120746721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5425722630680314782705243849295554915698131779091787478613014254219672597768188608004551334213379632454209787772420513367313504461846845996227667919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53502994605910120746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5233205296893095524807748166002071626455037747931702171122646096789906938611807993578012456753373636119880715945333671383572896957464936985021906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51604583173501480861696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * 53502994605910120746721 * (5233205296893095524807748166002071626455037747931702171122646096789906938611807993578012456753373636119880715945333671383572896957464936985021906944 : Int) = (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * 5425722630680314782705243849295554915698131779091787478613014254219672597768188608004551334213379632454209787772420513367313504461846845996227667919 * (51604583173501480861696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))) = N3.frac (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625) (5233205296893095524807748166002071626455037747931702171122646096789906938611807993578012456753373636119880715945333671383572896957464936985021906944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5233205296893095524807748166002071626455037747931702171122646096789906938611807993578012456753373636119880715945333671383572896957464936985021906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * (2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 : Int) = (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * 1 * 5233205296893095524807748166002071626455037747931702171122646096789906938611807993578012456753373636119880715945333671383572896957464936985021906944 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2)))) = N3.frac (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625) (2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G035082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G035082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((750945519737 : Int) * 137438953472 - (93868189967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G035082E0LogUp - q11EdgeS003G035082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750945519736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93868189967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (750945519736 : Int) = (1 : Int) * 1099511627776 * (93868189967 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082E0LogUp - q11EdgeS003G035082E0LogDown) / q11EdgeS003G035082E0LogDown) = N3.frac (1) (750945519736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2977307415139670232314015967307466501375288060377577990502166735548143764026391175454712241829889524551588771709570241129166520 : Int) * 2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 - (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * 7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603) * (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) = (-76821354225875290481995280577393678335794765219248587585210356883560001923219589525233189440920941973579187893479989379480468622089956362161173137085 : Int) * 7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 * 2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) = N3.frac (-76821354225875290481995280577393678335794765219248587585210356883560001923219589525233189440920941973579187893479989379480468622089956362161173137085) (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-76821354225875290481995280577393678335794765219248587585210356883560001923219589525233189440920941973579187893479989379480468622089956362161173137085 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344) * (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 : Int) = (163145641640813588373973291061052858448639218093750793794092721858205747953598343794802199995984086732232980726954521474186525913717111306067765691213808383298639647 : Int) * 201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogK : Rat) * L2.lo)) = N3.frac (163145641640813588373973291061052858448639218093750793794092721858205747953598343794802199995984086732232980726954521474186525913717111306067765691213808383298639647) (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2977307415139670232314015967307466501375288060377577990502166735548143764026391175454712241829889524551588771709570241129166520 : Int) * 2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 + (2039563417926438699298214542247490308920936832140643364545567873712209349220800008898687408054402042554285307566769120877283453492431640625 : Int) * 7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603) * (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) = (-76821353911782524121323720885468638829681257645424315435551278743542549371539349745229988070523081133201273340120052014198024006988304524326700480835 : Int) * 7808546897975590757771048758142012327450743801259917865086246402019227075330502134766469399449957909401657528759921697337917603 * 2616602648446547762403874083001035813227518873965851085561323048394953469305903996789006228376686818059940357972666835691786448478732468492510953472 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) = N3.frac (-76821353911782524121323720885468638829681257645424315435551278743542549371539349745229988070523081133201273340120052014198024006988304524326700480835) (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750945519736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-76821353911782524121323720885468638829681257645424315435551278743542549371539349745229988070523081133201273340120052014198024006988304524326700480835 : Int) * 750945519736 + (1 : Int) * 201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344) * (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) = (-76821353911514224492875021598181386731506526792064077134132990176933016823410787756016050190042439767857094703244398814084295661983607193401678788931 : Int) * 201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 * 750945519736 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogUp - q11EdgeS003G035082E0LogDown) / q11EdgeS003G035082E0LogDown)) = N3.frac (-76821353911514224492875021598181386731506526792064077134132990176933016823410787756016050190042439767857094703244398814084295661983607193401678788931) (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-76821353911514224492875021598181386731506526792064077134132990176933016823410787756016050190042439767857094703244398814084295661983607193401678788931 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344) * (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 : Int) = (163145641790712625730218662970672878426878055021335322585488349626966952053526945724178980268605320686176401913874022407055492580319262799046957002932075442730559713 : Int) * 201478403930384177705098304391079757618518953295370533588221874726411417136554607752753479585004884990615407563895346348267556532862400073923343417344 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogUp - q11EdgeS003G035082E0LogDown) / q11EdgeS003G035082E0LogDown)) + ((q11EdgeS003G035082E0LogK : Rat) * L2.hi)) = N3.frac (163145641790712625730218662970672878426878055021335322585488349626966952053526945724178980268605320686176401913874022407055492580319262799046957002932075442730559713) (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1867139256230 : Int) * 96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 ≤ (163145641640813588373973291061052858448639218093750793794092721858205747953598343794802199995984086732232980726954521474186525913717111306067765691213808383298639647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79878082119853306289544418379702891069236950293530253712612658219681109565736054341880617099263469014920929056924488268634695752100409535585676768842210599420035072 rfl
  have hInt115 : (163145641640813588373973291061052858448639218093750793794092721858205747953598343794802199995984086732232980726954521474186525913717111306067765691213808383298639647 : Int) * 1099511627776 < ((1867139256230 : Int)+1) * 96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16194307449612415653880905293106594184344551331230628468660742433400506424213461836609773480439330300825095820573826754915126355625878341460595231157789400579964927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogK : Rat) * L2.lo))) = N3.frac (1867139256230) 1099511627776 := root129_rdn_cert (1867139256230 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1867139257947 : Int)-1) * 96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 < (163145641790712625730218662970672878426878055021335322585488349626966952053526945724178980268605320686176401913874022407055492580319262799046957002932075442730559713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35392146537454919384502715749649883872864049465201061487475580481890143561364162820028373331311486630968669046123949167956241923089687367651362798713576220197388287 rfl
  have hInt119 : (163145641790712625730218662970672878426878055021335322585488349626966952053526945724178980268605320686176401913874022407055492580319262799046957002932075442730559713 : Int) * 1099511627776 ≤ (1867139257947 : Int) * 96072389569465721943425323672809485253581501624760882181273400653081615989949516178490390579702799315746024877498315023549822107726287877046272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60680243032010802558922607923159601380717452159559820693797820171191472428585353358462017248391312684777355831374365855593580184636600509394909201286423779802611712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogUp - q11EdgeS003G035082E0LogDown) / q11EdgeS003G035082E0LogDown)) + ((q11EdgeS003G035082E0LogK : Rat) * L2.hi))) = N3.frac (1867139257947) 1099511627776 := root129_rup_cert (1867139257947 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082E0LogPositive.lo = N3.frac (933569628115) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G035082E0LogPositive.hi = N3.frac (1867139257947) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1867139256230 : Int) * 549755813888 = (933569628115 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogK : Rat) * L2.lo))) = q11EdgeS003G035082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1867139257947 : Int) * 1099511627776 = (1867139257947 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082E0LogY * q11EdgeS003G035082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082E0LogY) * q11EdgeS003G035082E0LogP6) / ((1 : Rat) - (q11EdgeS003G035082E0LogY ^ 2))))) + ((q11EdgeS003G035082E0LogUp - q11EdgeS003G035082E0LogDown) / q11EdgeS003G035082E0LogDown)) + ((q11EdgeS003G035082E0LogK : Rat) * L2.hi))) = q11EdgeS003G035082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082E0LogValue : QI := ⟨((933569628115 : Rat) / 549755813888), ((1867139257947 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082E0LogValue_exact : logI q11EdgeS003G035082E0LogArgument = q11EdgeS003G035082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082E0LogArgument q11EdgeS003G035082E0LogK q11EdgeS003G035082E0LogPositive q11EdgeS003G035082E0LogValue q11EdgeS003G035082E0LogK_exact q11EdgeS003G035082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E0LogArgument = N3.frac (150307748867529152526493126585273264763677201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (150307748867529152526493126585273264763677201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150307748867529152526493126585273264763677200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082E0LogPositive.lo = N3.frac (933569628115) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082E0LogPositive.hi = N3.frac (1867139257947) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G035082E0LogValue.lo = N3.frac (933569628115) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082E0LogValue.hi = N3.frac (1867139257947) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (933569628115 : Int) * 549755813888 = (933569628115 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082E0LogPositive.lo = q11EdgeS003G035082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1867139257947 : Int) * 1099511627776 = (1867139257947 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G035082E0LogPositive.hi = q11EdgeS003G035082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082E0AtanMagnitude : Rat := ((11995208442300822172649 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082E0AtanReduced : Rat := ((2534309233950000000000 : Rat) / 11995208442300822172649)
def q11EdgeS003G035082E0AtanRatio : Rat := ((-1857971506500822172649 : Rat) / 50515143003153288690596)
def q11EdgeS003G035082E0AtanDown : Rat := ((-10110142989 : Rat) / 274877906944)
def q11EdgeS003G035082E0AtanUp : Rat := ((-40440571955 : Rat) / 1099511627776)
def q11EdgeS003G035082E0AtanIndex : Nat := 1
theorem q11EdgeS003G035082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082E0AtanArgument = q11EdgeS003G035082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082E0AtanArgument = N3.frac (11995208442300822172649) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (11995208442300822172649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11995208442300822172649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082E0AtanMagnitude = N3.frac (11995208442300822172649) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11995208442300822172649 : Int) * 2534309233950000000000 = (11995208442300822172649 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082E0AtanArgument = q11EdgeS003G035082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082E0AtanMagnitude = q11EdgeS003G035082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G035082E0AtanMagnitude = N3.frac (11995208442300822172649) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (11995208442300822172649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9460899208350822172648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (11995208442300822172649 : Int) = (2534309233950000000000 : Int) * 1 * (11995208442300822172649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082E0AtanMagnitude) = N3.frac (2534309233950000000000) (11995208442300822172649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082E0AtanReduced = N3.frac (2534309233950000000000) (11995208442300822172649) := rfl
  have hInt14 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 11995208442300822172649 = (2534309233950000000000 : Int) * 11995208442300822172649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082E0AtanMagnitude) = q11EdgeS003G035082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082E0AtanIndex_exact : atIdx q11EdgeS003G035082E0AtanReduced = q11EdgeS003G035082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G035082E0AtanReduced = N3.frac (2534309233950000000000) (11995208442300822172649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11995208442300822172649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11995208442300822172648 rfl
  have hInt12 : (1 : Int) * 11995208442300822172649 ≤ (2534309233950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279265429299177827351 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11995208442300822172649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11995208442300822172648 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2534309233950000000000 : Int) * 8 < (3 : Int) * 11995208442300822172649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15711151455302466517946 rfl
  have hBridge25 : q11EdgeS003G035082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082E0AtanIndex]
theorem q11EdgeS003G035082E0AtanRatio_exact : (q11EdgeS003G035082E0AtanReduced - (q11EdgeS003G035082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082E0AtanReduced * ((q11EdgeS003G035082E0AtanIndex : Rat) / 4)) = q11EdgeS003G035082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G035082E0AtanReduced = N3.frac (2534309233950000000000) (11995208442300822172649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47980833769203288690596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 4 - (1 : Int) * 11995208442300822172649) * (47980833769203288690596 : Int) = (-1857971506500822172649 : Int) * 11995208442300822172649 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082E0AtanReduced - ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1857971506500822172649) (47980833769203288690596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (1 : Int) * (11995208442300822172649 : Int) = (633577308487500000000 : Int) * 11995208442300822172649 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082E0AtanReduced * ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (633577308487500000000) (11995208442300822172649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11995208442300822172649 + (633577308487500000000 : Int) * 1) * (11995208442300822172649 : Int) = (12628785750788322172649 : Int) * 1 * 11995208442300822172649 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082E0AtanReduced * ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12628785750788322172649) (11995208442300822172649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47980833769203288690596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11995208442300822172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50515143003153288690596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12628785750788322172649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1857971506500822172649 : Int) * 11995208442300822172649 * (50515143003153288690596 : Int) = (-1857971506500822172649 : Int) * 47980833769203288690596 * (12628785750788322172649 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082E0AtanReduced - ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082E0AtanReduced * ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1857971506500822172649) (50515143003153288690596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082E0AtanRatio = N3.frac (-1857971506500822172649) (50515143003153288690596) := rfl
  have hInt35 : (50515143003153288690596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50515143003153288690596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1857971506500822172649 : Int) * 50515143003153288690596 = (-1857971506500822172649 : Int) * 50515143003153288690596 := rfl
  have hBridge38 : ((q11EdgeS003G035082E0AtanReduced - ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082E0AtanReduced * ((q11EdgeS003G035082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082E0AtanDown_exact : rdn q11EdgeS003G035082E0AtanRatio = q11EdgeS003G035082E0AtanDown := by
  have hBridge1 : q11EdgeS003G035082E0AtanRatio = N3.frac (-1857971506500822172649) (50515143003153288690596) := rfl
  have hInt2 : 0 < (50515143003153288690596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-40440571956 : Int) * 50515143003153288690596 ≤ (-1857971506500822172649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12504553258473662627152 rfl
  have hInt4 : (-1857971506500822172649 : Int) * 1099511627776 < ((-40440571956 : Int)+1) * 50515143003153288690596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38010589744679626063443 rfl
  have hBridge5 : (rdn q11EdgeS003G035082E0AtanRatio) = N3.frac (-40440571956) 1099511627776 := root129_rdn_cert (-40440571956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-40440571956 : Int) * 274877906944 = (-10110142989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082E0AtanRatio) = q11EdgeS003G035082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082E0AtanUp_exact : rup q11EdgeS003G035082E0AtanRatio = q11EdgeS003G035082E0AtanUp := by
  have hBridge1 : q11EdgeS003G035082E0AtanRatio = N3.frac (-1857971506500822172649) (50515143003153288690596) := rfl
  have hInt2 : 0 < (50515143003153288690596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-40440571955 : Int)-1) * 50515143003153288690596 < (-1857971506500822172649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12504553258473662627151 rfl
  have hInt4 : (-1857971506500822172649 : Int) * 1099511627776 ≤ (-40440571955 : Int) * 50515143003153288690596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38010589744679626063444 rfl
  have hBridge5 : (rup q11EdgeS003G035082E0AtanRatio) = N3.frac (-40440571955) 1099511627776 := root129_rup_cert (-40440571955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082E0AtanUp = N3.frac (-40440571955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-40440571955 : Int) * 1099511627776 = (-40440571955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082E0AtanRatio) = q11EdgeS003G035082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082E0AtanH0 : Rat := ((947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G035082E0AtanH1 : Rat := ((12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G035082E0AtanH2 : Rat := ((33182593081947341475249260673005655758219060254347286904529246897197237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G035082E0AtanH3 : Rat := ((62732895806473644694165472726186713795222832375 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G035082E0AtanH4 : Rat := ((830216566063735324923407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G035082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082E0AtanP1 : Rat := ((102214991258025854121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G035082E0AtanP2 : Rat := ((10447904437878301780067997216871572682641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G035082E0AtanP3 : Rat := ((1067932460782420141903069516765592525253134084233975295013561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G035082E0AtanP4 : Rat := ((109158707143037113099766266584582923533497113814862210490642117996038029302734881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G035082E0AtanP5 : Rat := ((11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G035082E0AtanP6 : Rat := ((1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G035082E0AtanH6_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 6 0 = q11EdgeS003G035082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082E0AtanH5_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 5 1 = q11EdgeS003G035082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102214991258025854121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH6)) = q11EdgeS003G035082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E0AtanDown ^ 2) 5 0 q11EdgeS003G035082E0AtanH6 q11EdgeS003G035082E0AtanH5 q11EdgeS003G035082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4389878b2c989d4f : q11EdgeS003G035082E0AtanH4 = N3.frac (830216566063735324923407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanH4_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 4 2 = q11EdgeS003G035082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH4 = N3.frac (830216566063735324923407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4389878b2c989d4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102214991258025854121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-102214991258025854121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH5) = N3.frac (-102214991258025854121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-102214991258025854121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830216566063735324923407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH5)) = N3.frac (830216566063735324923407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830216566063735324923407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830216566063735324923407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH5)) = q11EdgeS003G035082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E0AtanDown ^ 2) 4 1 q11EdgeS003G035082E0AtanH5 q11EdgeS003G035082E0AtanH4 q11EdgeS003G035082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fcf15a649047f8a5 : q11EdgeS003G035082E0AtanH3 = N3.frac (62732895806473644694165472726186713795222832375) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanH3_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 3 3 = q11EdgeS003G035082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH3 = N3.frac (62732895806473644694165472726186713795222832375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fcf15a649047f8a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E0AtanH4 = N3.frac (830216566063735324923407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4389878b2c989d4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102214991258025854121 : Int) * (830216566063735324923407 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-9428953226941438914158561370153172231145583 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH4) = N3.frac (-9428953226941438914158561370153172231145583) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-9428953226941438914158561370153172231145583 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62732895806473644694165472726186713795222832375 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH4)) = N3.frac (62732895806473644694165472726186713795222832375) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62732895806473644694165472726186713795222832375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62732895806473644694165472726186713795222832375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH4)) = q11EdgeS003G035082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E0AtanDown ^ 2) 3 2 q11EdgeS003G035082E0AtanH4 q11EdgeS003G035082E0AtanH3 q11EdgeS003G035082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d854e4c193732eb : q11EdgeS003G035082E0AtanH2 = N3.frac (33182593081947341475249260673005655758219060254347286904529246897197237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanH2_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 2 4 = q11EdgeS003G035082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH2 = N3.frac (33182593081947341475249260673005655758219060254347286904529246897197237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d854e4c193732eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E0AtanH3 = N3.frac (62732895806473644694165472726186713795222832375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fcf15a649047f8a5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-102214991258025854121 : Int) * (62732895806473644694165472726186713795222832375 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-6412242396449350356100382840505846340380334844539678438080185967375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH3) = N3.frac (-6412242396449350356100382840505846340380334844539678438080185967375) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-6412242396449350356100382840505846340380334844539678438080185967375 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33182593081947341475249260673005655758219060254347286904529246897197237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH3)) = N3.frac (33182593081947341475249260673005655758219060254347286904529246897197237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33182593081947341475249260673005655758219060254347286904529246897197237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33182593081947341475249260673005655758219060254347286904529246897197237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH3)) = q11EdgeS003G035082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E0AtanDown ^ 2) 2 3 q11EdgeS003G035082E0AtanH3 q11EdgeS003G035082E0AtanH2 q11EdgeS003G035082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_95011ff1ec48385e : q11EdgeS003G035082E0AtanH1 = N3.frac (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanH1_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 1 5 = q11EdgeS003G035082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH1 = N3.frac (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95011ff1ec48385e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E0AtanH2 = N3.frac (33182593081947341475249260673005655758219060254347286904529246897197237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d854e4c193732eb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-102214991258025854121 : Int) * (33182593081947341475249260673005655758219060254347286904529246897197237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-3391758461789876693285578432544365712801519035204740529770797037733990619254073157926263677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH2) = N3.frac (-3391758461789876693285578432544365712801519035204740529770797037733990619254073157926263677) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-3391758461789876693285578432544365712801519035204740529770797037733990619254073157926263677 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH2)) = N3.frac (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH2)) = q11EdgeS003G035082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E0AtanDown ^ 2) 1 4 q11EdgeS003G035082E0AtanH2 q11EdgeS003G035082E0AtanH1 q11EdgeS003G035082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5d5684438468f1c : q11EdgeS003G035082E0AtanH0 = N3.frac (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanH0_exact : hsum (-q11EdgeS003G035082E0AtanDown ^ 2) 0 6 = q11EdgeS003G035082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge8 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (-102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082E0AtanH0 = N3.frac (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5d5684438468f1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082E0AtanH1 = N3.frac (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95011ff1ec48385e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-102214991258025854121 : Int) * (12537966338835064661333768705304136374938640747876553082329312776909786834684391890615949045129 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-427189373239149519453638022531217741691028640271414206786311596888478343525429893307754487049328528664474866542203 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH1) = N3.frac (-427189373239149519453638022531217741691028640271414206786311596888478343525429893307754487049328528664474866542203) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-427189373239149519453638022531217741691028640271414206786311596888478343525429893307754487049328528664474866542203 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH1)) = N3.frac (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082E0AtanDown ^ 2)) * q11EdgeS003G035082E0AtanH1)) = q11EdgeS003G035082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082E0AtanDown ^ 2) 0 5 q11EdgeS003G035082E0AtanH1 q11EdgeS003G035082E0AtanH0 q11EdgeS003G035082E0AtanH1_exact hBridge33
theorem q11EdgeS003G035082E0AtanP0_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db76014c0ac215ac : q11EdgeS003G035082E0AtanP1 = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanP1_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP1 = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db76014c0ac215ac
  have hBridge2 : q11EdgeS003G035082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge10 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102214991258025854121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0AtanP0 * (q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102214991258025854121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (102214991258025854121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E0AtanP0 * (q11EdgeS003G035082E0AtanDown ^ 2)) = q11EdgeS003G035082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0AtanDown ^ 2) 0 q11EdgeS003G035082E0AtanP0 q11EdgeS003G035082E0AtanP1 q11EdgeS003G035082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_453a36d961f6370f : q11EdgeS003G035082E0AtanP2 = N3.frac (10447904437878301780067997216871572682641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanP2_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP2 = N3.frac (10447904437878301780067997216871572682641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_453a36d961f6370f
  have hBridge2 : q11EdgeS003G035082E0AtanP1 = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db76014c0ac215ac
  have hBridge3 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge10 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102214991258025854121 : Int) * (102214991258025854121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (10447904437878301780067997216871572682641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0AtanP1 * (q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (10447904437878301780067997216871572682641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10447904437878301780067997216871572682641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (10447904437878301780067997216871572682641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E0AtanP1 * (q11EdgeS003G035082E0AtanDown ^ 2)) = q11EdgeS003G035082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0AtanDown ^ 2) 1 q11EdgeS003G035082E0AtanP1 q11EdgeS003G035082E0AtanP2 q11EdgeS003G035082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5e67a3e168c556c : q11EdgeS003G035082E0AtanP3 = N3.frac (1067932460782420141903069516765592525253134084233975295013561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanP3_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP3 = N3.frac (1067932460782420141903069516765592525253134084233975295013561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f5e67a3e168c556c
  have hBridge2 : q11EdgeS003G035082E0AtanP2 = N3.frac (10447904437878301780067997216871572682641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_453a36d961f6370f
  have hBridge3 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge10 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10447904437878301780067997216871572682641 : Int) * (102214991258025854121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1067932460782420141903069516765592525253134084233975295013561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0AtanP2 * (q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (1067932460782420141903069516765592525253134084233975295013561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1067932460782420141903069516765592525253134084233975295013561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1067932460782420141903069516765592525253134084233975295013561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E0AtanP2 * (q11EdgeS003G035082E0AtanDown ^ 2)) = q11EdgeS003G035082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0AtanDown ^ 2) 2 q11EdgeS003G035082E0AtanP2 q11EdgeS003G035082E0AtanP3 q11EdgeS003G035082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ca418c24ba93178 : q11EdgeS003G035082E0AtanP4 = N3.frac (109158707143037113099766266584582923533497113814862210490642117996038029302734881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanP4_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP4 = N3.frac (109158707143037113099766266584582923533497113814862210490642117996038029302734881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ca418c24ba93178
  have hBridge2 : q11EdgeS003G035082E0AtanP3 = N3.frac (1067932460782420141903069516765592525253134084233975295013561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f5e67a3e168c556c
  have hBridge3 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge10 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1067932460782420141903069516765592525253134084233975295013561 : Int) * (102214991258025854121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (109158707143037113099766266584582923533497113814862210490642117996038029302734881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0AtanP3 * (q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (109158707143037113099766266584582923533497113814862210490642117996038029302734881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109158707143037113099766266584582923533497113814862210490642117996038029302734881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (109158707143037113099766266584582923533497113814862210490642117996038029302734881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E0AtanP3 * (q11EdgeS003G035082E0AtanDown ^ 2)) = q11EdgeS003G035082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0AtanDown ^ 2) 3 q11EdgeS003G035082E0AtanP3 q11EdgeS003G035082E0AtanP4 q11EdgeS003G035082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12a362dbb7f17793 : q11EdgeS003G035082E0AtanP5 = N3.frac (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanP5_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP5 = N3.frac (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12a362dbb7f17793
  have hBridge2 : q11EdgeS003G035082E0AtanP4 = N3.frac (109158707143037113099766266584582923533497113814862210490642117996038029302734881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ca418c24ba93178
  have hBridge3 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge10 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109158707143037113099766266584582923533497113814862210490642117996038029302734881 : Int) * (102214991258025854121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0AtanP4 * (q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E0AtanP4 * (q11EdgeS003G035082E0AtanDown ^ 2)) = q11EdgeS003G035082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0AtanDown ^ 2) 4 q11EdgeS003G035082E0AtanP4 q11EdgeS003G035082E0AtanP5 q11EdgeS003G035082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6fdc6ac202977332 : q11EdgeS003G035082E0AtanP6 = N3.frac (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanP6_exact : (q11EdgeS003G035082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G035082E0AtanP6 = N3.frac (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6fdc6ac202977332
  have hBridge2 : q11EdgeS003G035082E0AtanP5 = N3.frac (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_12a362dbb7f17793
  have hBridge3 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10110142989 : Int) * (-10110142989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102214991258025854121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082E0AtanDown ^ 2) = (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanDown) := pow_two q11EdgeS003G035082E0AtanDown
  have hBridge10 : (q11EdgeS003G035082E0AtanDown ^ 2) = N3.frac (102214991258025854121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11157656296362942873484845866616013088680486022393940657709260200959984174500959541636864751244294601 : Int) * (102214991258025854121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082E0AtanP5 * (q11EdgeS003G035082E0AtanDown ^ 2)) = N3.frac (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082E0AtanP5 * (q11EdgeS003G035082E0AtanDown ^ 2)) = q11EdgeS003G035082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082E0AtanDown ^ 2) 5 q11EdgeS003G035082E0AtanP5 q11EdgeS003G035082E0AtanP6 q11EdgeS003G035082E0AtanP5_exact hBridge19
def q11EdgeS003G035082E0AtanSeries : QI := ⟨((-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029 : Rat) / (5005 * 2 ^ 494)), ((-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G035082E0AtanShifted : QI := ⟨((5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299 : Rat) / (477313995361328125 * 2 ^ 494)), ((5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G035082E0AtanPositive : QI := ⟨((33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827 : Rat) / (477313995361328125 * 2 ^ 494)), ((33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G035082E0AtanValue : QI := ⟨((749087144099 : Rat) / 549755813888), ((187271786025 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_60a16b33a2197301 : q11EdgeS003G035082E0AtanSeries.lo = N3.frac (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78a5ac02415aefb5 : q11EdgeS003G035082E0AtanSeries.hi = N3.frac (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanSeries_exact : atser q11EdgeS003G035082E0AtanRatio = q11EdgeS003G035082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082E0AtanRatio q11EdgeS003G035082E0AtanDown q11EdgeS003G035082E0AtanUp q11EdgeS003G035082E0AtanH0 q11EdgeS003G035082E0AtanP6 q11EdgeS003G035082E0AtanSeries
    q11EdgeS003G035082E0AtanDown_exact q11EdgeS003G035082E0AtanUp_exact q11EdgeS003G035082E0AtanH0_exact q11EdgeS003G035082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E0AtanDown = N3.frac (-10110142989) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G035082E0AtanUp = N3.frac (-40440571955) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082E0AtanH0 = N3.frac (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5d5684438468f1c
  have hBridge7 : q11EdgeS003G035082E0AtanP6 = N3.frac (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6fdc6ac202977332
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10110142989 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10110142988 rfl
  have hBridge11 : q11EdgeS003G035082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-10110142989 : Int) * (947683584727503006526010764387174489443040197555303396240719498442774201783126200443848027271118954078245011150215557 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-9581216549923151996905368975707523045962207368158925571270999193496810013867744653919578821096584095759181756904578639442279873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanH0) = N3.frac (-9581216549923151996905368975707523045962207368158925571270999193496810013867744653919578821096584095759181756904578639442279873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082E0AtanDown) = N3.frac (10110142989) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10110142989) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10110142989 : Int) * (1140479740792795334404369499636600376798991297797120165575884583398203340400490029808029450481569501302930902951173900721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) = N3.frac (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) / (13 : Rat)) = N3.frac (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-9581216549923151996905368975707523045962207368158925571270999193496810013867744653919578821096584095759181756904578639442279873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanH0) - (((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) / (13 : Rat))) = N3.frac (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-9581216549923151996905368975707523045962207368158925571270999193496810013867744653919578821096584095759181756904578639442279873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11530413255472817051840246787716413347289080131695565586387548668316531297146394727028049964691762567314053233623250221694200195069 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-9411171307298390605801384434512677297662686160184561768586967236640714999957123425480773436637989706620885687119021430983226218396831986333538070944899 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanH0) + (((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) / (13 : Rat))) = N3.frac (-9411171307298390605801384434512677297662686160184561768586967236640714999957123425480773436637989706620885687119021430983226218396831986333538070944899) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-40440571955 : Int) * 274877906944 - (-10110142989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G035082E0AtanUp - q11EdgeS003G035082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-9411171307298390605801384434512677297662686160184561768586967236640714999957123425480773436637989706620885687119021430983226218396831986333538070944899 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanH0) + (((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G035082E0AtanUp - q11EdgeS003G035082E0AtanDown)) = N3.frac (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082E0AtanSeries.lo = N3.frac (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60a16b33a2197301
  have hBridge53 : q11EdgeS003G035082E0AtanSeries.hi = N3.frac (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78a5ac02415aefb5
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanH0) - (((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) / (13 : Rat))) = q11EdgeS003G035082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082E0AtanDown * q11EdgeS003G035082E0AtanH0) + (((-q11EdgeS003G035082E0AtanDown) * q11EdgeS003G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G035082E0AtanUp - q11EdgeS003G035082E0AtanDown)) = q11EdgeS003G035082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a195f88cfd65b159 : q11EdgeS003G035082E0AtanShifted.lo = N3.frac (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e806d91983bcf8ca : q11EdgeS003G035082E0AtanShifted.hi = N3.frac (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanShifted_exact : atanS q11EdgeS003G035082E0AtanReduced = q11EdgeS003G035082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082E0AtanReduced q11EdgeS003G035082E0AtanRatio q11EdgeS003G035082E0AtanIndex q11EdgeS003G035082E0AtanSeries q11EdgeS003G035082E0AtanShifted
    q11EdgeS003G035082E0AtanIndex_exact q11EdgeS003G035082E0AtanRatio_exact q11EdgeS003G035082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082E0AtanSeries.lo = N3.frac (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60a16b33a2197301
  have hBridge9 : q11EdgeS003G035082E0AtanSeries.hi = N3.frac (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78a5ac02415aefb5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-9411171307298390614679802641226746427579676186726200045999558938046300501475535900084502535440713646432484159931678607815047208286734657038072221148029 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082E0AtanSeries.lo) = N3.frac (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-9411171307065569625635015635331917895520000547740403367931605515571348059355581048712289813838144189256252941798597980062307036281162182739860224334979 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082E0AtanSeries.hi) = N3.frac (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082E0AtanShifted.lo = N3.frac (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a195f88cfd65b159
  have hBridge21 : q11EdgeS003G035082E0AtanShifted.hi = N3.frac (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e806d91983bcf8ca
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082E0AtanSeries.lo) = q11EdgeS003G035082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082E0AtanSeries.hi) = q11EdgeS003G035082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b3a99db36da3663f : q11EdgeS003G035082E0AtanPositive.lo = N3.frac (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_272b9112a0d64974 : q11EdgeS003G035082E0AtanPositive.hi = N3.frac (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082E0AtanPositive_exact : atanP q11EdgeS003G035082E0AtanMagnitude = q11EdgeS003G035082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082E0AtanMagnitude q11EdgeS003G035082E0AtanReduced q11EdgeS003G035082E0AtanShifted q11EdgeS003G035082E0AtanPositive
    q11EdgeS003G035082E0AtanReduced_exact q11EdgeS003G035082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E0AtanMagnitude = N3.frac (11995208442300822172649) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (11995208442300822172649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9460899208350822172648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082E0AtanShifted.lo = N3.frac (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a195f88cfd65b159
  have hBridge24 : q11EdgeS003G035082E0AtanShifted.hi = N3.frac (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e806d91983bcf8ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (5083156922005155293098155698682020071194150422778393015572239302479398984570225234810461971772277423671289336399565316585540616329133140589394771697867879395717892333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082E0AtanShifted.hi) = N3.frac (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (5083156921982951753292098173461045676260790695872070692920439376437903132638646036744370563214720500112487429717462247772968037665793652878966783326526184825439041299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082E0AtanShifted.lo) = N3.frac (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082E0AtanPositive.lo = N3.frac (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3a99db36da3663f
  have hBridge46 : q11EdgeS003G035082E0AtanPositive.hi = N3.frac (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_272b9112a0d64974
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082E0AtanShifted.hi) = q11EdgeS003G035082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082E0AtanShifted.lo) = q11EdgeS003G035082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082E0AtanValue_exact : atanI q11EdgeS003G035082E0AtanArgument = q11EdgeS003G035082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082E0AtanArgument q11EdgeS003G035082E0AtanMagnitude q11EdgeS003G035082E0AtanPositive q11EdgeS003G035082E0AtanValue
    q11EdgeS003G035082E0AtanMagnitude_exact q11EdgeS003G035082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E0AtanArgument = N3.frac (11995208442300822172649) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (11995208442300822172649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11995208442300822172649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082E0AtanPositive.lo = N3.frac (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3a99db36da3663f
  have hBridge10 : q11EdgeS003G035082E0AtanPositive.hi = N3.frac (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_272b9112a0d64974
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1498174288198 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15115675488334947670751459661538373343331395910497929598374537025798465502598725140941476509218132753175370082105539506667432680593060162680962468457516167019733450752 rfl
  have hInt13 : (33264771102757874073588732552134839162399513504690474017961980106007247353377192482382449381107007314973133131808795842862005546971096460818821539138697191523949655827 : Int) * 1099511627776 < ((1498174288198 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9297373721558085326224937424578497532093188002061727604828713885021824423640223185155604812395581802535463965179835723944625316711374006003384923542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G035082E0AtanPositive.lo) = N3.frac (1498174288198) 1099511627776 := root129_rdn_cert (1498174288198 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1498174288200 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15115676607201592953308190612152533075280613378612337797462660105233543471923510609008669633308267190486835903113998596772306480925327184747305987686837324190995972095 rfl
  have hInt17 : (33264771102780077613516855323405278722317755217027380694990902951611541491324787935002642239295758980162420445098967484453132295870862824682309817496561056937650243821 : Int) * 1099511627776 ≤ (1498174288200 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9297372602691440043668206473964337800143970533947319405740590805586746454315437717088411688305447365223998144171376633839751516379106983937041404313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G035082E0AtanPositive.hi) = N3.frac (1498174288200) 1099511627776 := root129_rup_cert (1498174288200 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082E0AtanValue.lo = N3.frac (749087144099) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G035082E0AtanValue.hi = N3.frac (187271786025) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1498174288198 : Int) * 549755813888 = (749087144099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082E0AtanPositive.lo) = q11EdgeS003G035082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1498174288200 : Int) * 137438953472 = (187271786025 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082E0AtanPositive.hi) = q11EdgeS003G035082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082E0 : EV := ⟨⟨((344393731523 : Rat) / 1099511627776), ((21524608343 : Rat) / 68719476736)⟩, ⟨((933569628115 : Rat) / 1099511627776), ((1867139257947 : Rat) / 2199023255552)⟩, ⟨((749087144099 : Rat) / 549755813888), ((187271786025 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G035082E0AtU_exact : edge q11EdgeS003G035082E0U q11EdgeS003G035082Y = q11EdgeS003G035082E0 := by
  refine q11Edge082_exact q11EdgeS003G035082E0U q11EdgeS003G035082Y q11EdgeS003G035082E0LogArgument q11EdgeS003G035082E0AtanArgument q11EdgeS003G035082E0LogValue q11EdgeS003G035082E0AtanValue q11EdgeS003G035082E0
    q11EdgeS003G035082E0LogArgument_exact q11EdgeS003G035082E0AtanArgument_exact q11EdgeS003G035082E0LogValue_exact q11EdgeS003G035082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082E0U = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (5244950450726883005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5244950450726883004999 rfl
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (11995208442300822172649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11995208442300822172649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082E0LogValue.lo = N3.frac (933569628115) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082E0LogValue.hi = N3.frac (1867139257947) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (933569628115 : Int) * (1099511627776 : Int) = (933569628115 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) = N3.frac (933569628115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1867139257947 : Int) * (2199023255552 : Int) = (1867139257947 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) = N3.frac (1867139257947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082E0AtanValue.lo = N3.frac (749087144099) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G035082E0AtanValue.hi = N3.frac (187271786025) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((933569628115 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-165941999661 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) - (1 : Rat)) = N3.frac (-165941999661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11995208442300822172649 : Int) * (-165941999661 : Int) * (5766884007683180015230260346880000 : Int) = (-1990508875265907371033741641471989 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1990508875265907371033741641471989) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (749087144099 : Int) * (4505378131002484386898640896 : Int) = (2966278853630203051501640625 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.lo) = N3.frac (2966278853630203051501640625) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1990508875265907371033741641471989 : Int) * 4505378131002484386898640896 + (2966278853630203051501640625 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (1806328057380752534888358358528011 : Int) * 5766884007683180015230260346880000 * 4505378131002484386898640896 := rfl
  have hBridge57 : ((q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.lo)) = N3.frac (1806328057380752534888358358528011) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1867139257947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-331883997605 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) - (1 : Rat)) = N3.frac (-331883997605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11995208442300822172649 : Int) * (-331883997605 : Int) * (2306753603073272006092104138752000 : Int) = (-796203545987208369327394322501129 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) - (1 : Rat))) = N3.frac (-796203545987208369327394322501129) (2306753603073272006092104138752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1126344532750621096724660224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (187271786025 : Int) * (1126344532750621096724660224 : Int) = (741569713408540727419921875 : Int) * 1048990090145376601 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.hi) = N3.frac (741569713408540727419921875) (1126344532750621096724660224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1126344532750621096724660224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2306753603073272006092104138752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-796203545987208369327394322501129 : Int) * 1126344532750621096724660224 + (741569713408540727419921875 : Int) * 2306753603073272006092104138752000) * (2306753603073272006092104138752000 : Int) = (722531227073483040428605677498871 : Int) * 2306753603073272006092104138752000 * 1126344532750621096724660224 := rfl
  have hBridge77 : ((q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.hi)) = N3.frac (722531227073483040428605677498871) (2306753603073272006092104138752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (344393731523 : Int) * 5766884007683180015230260346880000 ≤ (1806328057380752534888358358528011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847783238847796288765215203393536 rfl
  have hInt80 : (1806328057380752534888358358528011 : Int) * 1099511627776 < ((344393731523 : Int)+1) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919100768835383726465045143486463 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.lo))) = N3.frac (344393731523) 1099511627776 := root129_rdn_cert (344393731523 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2306753603073272006092104138752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((344393733488 : Int)-1) * 2306753603073272006092104138752000 < (722531227073483040428605677498871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562595148443892044412992824016895 rfl
  have hInt84 : (722531227073483040428605677498871 : Int) * 1099511627776 ≤ (344393733488 : Int) * 2306753603073272006092104138752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744158454629379961679111314735104 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.hi))) = N3.frac (344393733488) 1099511627776 := root129_rup_cert (344393733488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082E0.g.lo = N3.frac (344393731523) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (344393731523 : Int) * 1099511627776 = (344393731523 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.lo))) = q11EdgeS003G035082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082E0.g.hi = N3.frac (21524608343) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (344393733488 : Int) * 68719476736 = (21524608343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082E0AtanValue.hi))) = q11EdgeS003G035082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082E0.l.lo = N3.frac (933569628115) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933569628115 : Int) * 1099511627776 = (933569628115 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.lo) = q11EdgeS003G035082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082E0.l.hi = N3.frac (1867139257947) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1867139257947 : Int) * 2199023255552 = (1867139257947 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082E0LogValue.hi) = q11EdgeS003G035082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082E0.a.lo = N3.frac (749087144099) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (749087144099 : Int) * 549755813888 = (749087144099 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G035082E0AtanValue.lo = q11EdgeS003G035082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082E0.a.hi = N3.frac (187271786025) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (187271786025 : Int) * 137438953472 = (187271786025 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G035082E0AtanValue.hi = q11EdgeS003G035082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082E0_exact : edge (q11EdgeS003G035082X) q11EdgeS003G035082Y = q11EdgeS003G035082E0 := by
  rw [q11EdgeS003G035082E0U_exact]
  exact q11EdgeS003G035082E0AtU_exact

end Li2Lean.P0.Q11Data
end
