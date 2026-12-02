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
def q11EdgeS003G035082F02U : Rat := ((25107584569118029685149 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082F02LogArgument : Rat := ((636813526188698032196678352738138372071152201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082F02AtanArgument : Rat := ((25107584569118029685149 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082F02U_exact : q11EdgeS003G035082X + frequencyEdge 2 = q11EdgeS003G035082F02U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 2 + (5 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (25107584569118029685149 : Int) * 5244950450726883005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G035082X + frequencyEdge 2) = N3.frac (25107584569118029685149) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082F02U = N3.frac (25107584569118029685149) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25107584569118029685149 : Int) * 5244950450726883005000 = (25107584569118029685149 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X + frequencyEdge 2) = q11EdgeS003G035082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082F02LogArgument_exact : q11EdgeS003G035082F02U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082F02LogArgument := by
  have hBridge1 : q11EdgeS003G035082F02U = N3.frac (25107584569118029685149) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25107584569118029685149 : Int) * (25107584569118029685149 : Int) * (27509505230580133188872563402957830025000000 : Int) = (630390802895413796364075852738138372071152201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082F02U * q11EdgeS003G035082F02U) = N3.frac (630390802895413796364075852738138372071152201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02U ^ 2) = (q11EdgeS003G035082F02U * q11EdgeS003G035082F02U) := pow_two q11EdgeS003G035082F02U
  have hBridge8 : (q11EdgeS003G035082F02U ^ 2) = N3.frac (630390802895413796364075852738138372071152201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((630390802895413796364075852738138372071152201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (636813526188698032196678352738138372071152201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082F02U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (636813526188698032196678352738138372071152201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082F02LogArgument = N3.frac (636813526188698032196678352738138372071152201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636813526188698032196678352738138372071152201 : Int) * 27509505230580133188872563402957830025000000 = (636813526188698032196678352738138372071152201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082F02U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082F02AtanArgument_exact : q11EdgeS003G035082F02U / q11EdgeS003G035082Y = q11EdgeS003G035082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G035082F02U = N3.frac (25107584569118029685149) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25107584569118029685149 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (25107584569118029685149 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082F02U / q11EdgeS003G035082Y) = N3.frac (25107584569118029685149) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082F02AtanArgument = N3.frac (25107584569118029685149) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25107584569118029685149 : Int) * 2534309233950000000000 = (25107584569118029685149 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082F02U / q11EdgeS003G035082Y) = q11EdgeS003G035082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082F02LogK : Int := 5
def q11EdgeS003G035082F02LogDown : Rat := ((795388574445 : Rat) / 1099511627776)
def q11EdgeS003G035082F02LogUp : Rat := ((397694287223 : Rat) / 549755813888)
def q11EdgeS003G035082F02LogY : Rat := ((-304123053331 : Rat) / 1894900202221)
theorem q11EdgeS003G035082F02LogK_exact : logRed q11EdgeS003G035082F02LogArgument = q11EdgeS003G035082F02LogK := by
  have hBridge1 : q11EdgeS003G035082F02LogArgument = N3.frac (636813526188698032196678352738138372071152201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12630540653666098665652732163225094404312199 : Int) * 636813526188698032196678352738138372071152201 + (292382544284719237281556304277559464046424194 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082F02LogArgument.num = (636813526188698032196678352738138372071152201 : Int) ∧ q11EdgeS003G035082F02LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (-12630540653666098665652732163225094404312199) (292382544284719237281556304277559464046424194) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 636813526188698032196678352738138372071152201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (636813526188698032196678352738138372071152201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 636813526188698032196678352738138372071152201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (440152083689282131021961014447325280400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636813526188698032196678352738138372071152201 : Int) * 1 * (440152083689282131021961014447325280400000000 : Int) = (636813526188698032196678352738138372071152201 : Int) * 27509505230580133188872563402957830025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082F02LogArgument / pow2z (4 : Int)) = N3.frac (636813526188698032196678352738138372071152201) (440152083689282131021961014447325280400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (440152083689282131021961014447325280400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440152083689282131021961014447325280399999999 rfl
  have hInt41 : (4 : Int) * 440152083689282131021961014447325280400000000 < (636813526188698032196678352738138372071152201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149832243808965572502191000425113994613456602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G035082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G035082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 636813526188698032196678352738138372071152201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G035082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G035082F02LogDown_exact : rdn (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK) = q11EdgeS003G035082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogArgument = N3.frac (636813526188698032196678352738138372071152201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880304167378564262043922028894650560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (636813526188698032196678352738138372071152201 : Int) * 1 * (880304167378564262043922028894650560800000000 : Int) = (636813526188698032196678352738138372071152201 : Int) * 27509505230580133188872563402957830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK) = N3.frac (636813526188698032196678352738138372071152201) (880304167378564262043922028894650560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (880304167378564262043922028894650560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795388574445 : Int) * 880304167378564262043922028894650560800000000 ≤ (636813526188698032196678352738138372071152201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280877676759308060164619510747494257355134976 rfl
  have hInt18 : (636813526188698032196678352738138372071152201 : Int) * 1099511627776 < ((795388574445 : Int)+1) * 880304167378564262043922028894650560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599426490619256201879302518147156303444865023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK)) = N3.frac (795388574445) 1099511627776 := root129_rdn_cert (795388574445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F02LogDown = N3.frac (795388574445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795388574445 : Int) * 1099511627776 = (795388574445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK)) = q11EdgeS003G035082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F02LogUp_exact : rup (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK) = q11EdgeS003G035082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogArgument = N3.frac (636813526188698032196678352738138372071152201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (880304167378564262043922028894650560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (636813526188698032196678352738138372071152201 : Int) * 1 * (880304167378564262043922028894650560800000000 : Int) = (636813526188698032196678352738138372071152201 : Int) * 27509505230580133188872563402957830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK) = N3.frac (636813526188698032196678352738138372071152201) (880304167378564262043922028894650560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (880304167378564262043922028894650560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795388574446 : Int)-1) * 880304167378564262043922028894650560800000000 < (636813526188698032196678352738138372071152201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280877676759308060164619510747494257355134975 rfl
  have hInt18 : (636813526188698032196678352738138372071152201 : Int) * 1099511627776 ≤ (795388574446 : Int) * 880304167378564262043922028894650560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599426490619256201879302518147156303444865024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK)) = N3.frac (795388574446) 1099511627776 := root129_rup_cert (795388574446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F02LogUp = N3.frac (397694287223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795388574446 : Int) * 549755813888 = (397694287223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082F02LogArgument / pow2z q11EdgeS003G035082F02LogK)) = q11EdgeS003G035082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F02LogY_exact : logCoordinate q11EdgeS003G035082F02LogDown = q11EdgeS003G035082F02LogY := by
  have hBridge1 : q11EdgeS003G035082F02LogDown = N3.frac (795388574445) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795388574445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304123053331 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082F02LogDown - (1 : Rat)) = N3.frac (-304123053331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795388574445 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894900202221 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082F02LogDown + (1 : Rat)) = N3.frac (1894900202221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304123053331 : Int) * 1099511627776 * (1894900202221 : Int) = (-304123053331 : Int) * 1099511627776 * (1894900202221 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082F02LogDown - (1 : Rat)) / (q11EdgeS003G035082F02LogDown + (1 : Rat))) = N3.frac (-304123053331) (1894900202221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082F02LogDown = ((q11EdgeS003G035082F02LogDown - (1 : Rat)) / (q11EdgeS003G035082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082F02LogDown = N3.frac (-304123053331) (1894900202221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt23 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304123053331 : Int) * 1894900202221 = (-304123053331 : Int) * 1894900202221 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082F02LogDown = q11EdgeS003G035082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082F02LogH0 : Rat := ((2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028 : Rat) / 2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465)
def q11EdgeS003G035082F02LogH1 : Rat := ((195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083 : Rat) / 575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865)
def q11EdgeS003G035082F02LogH2 : Rat := ((32683593485152003251448679408687592166844198831340146351760054677258658737248 : Rat) / 160406252141938092085068800493477987203093619908441345841868610291413028147265)
def q11EdgeS003G035082F02LogH3 : Rat := ((1302492466673604264002107188151605923640813998941919 : Rat) / 8934671780986562603597406369484636086407323527977733)
def q11EdgeS003G035082F02LogH4 : Rat := ((40329532024255386058421300 : Rat) / 355474030861341482639951259)
def q11EdgeS003G035082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F02LogP1 : Rat := ((92490831567370270195561 : Rat) / 3590646776377186693332841)
def q11EdgeS003G035082F02LogP2 : Rat := ((8554553924023656872072962304165894781184104721 : Rat) / 12892744272707882544873602264768594641280409131281)
def q11EdgeS003G035082F02LogP3 : Rat := ((791217806120858459032687781975360813944167437593316115565189373343481 : Rat) / 46293290661453994829745685568103315210128028833605006014969295899397699321)
def q11EdgeS003G035082F02LogP4 : Rat := ((73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841 : Rat) / 166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961)
def q11EdgeS003G035082F02LogP5 : Rat := ((6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801 : Rat) / 596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201)
def q11EdgeS003G035082F02LogP6 : Rat := ((626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361 : Rat) / 2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041)
theorem q11EdgeS003G035082F02LogH6_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 6 0 = q11EdgeS003G035082F02LogH6 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082F02LogH5_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 5 1 = q11EdgeS003G035082F02LogH5 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92490831567370270195561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3590646776377186693332841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH6)) = q11EdgeS003G035082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 5 0 q11EdgeS003G035082F02LogH6 q11EdgeS003G035082F02LogH5 q11EdgeS003G035082F02LogH6_exact hBridge32
theorem q11EdgeS003G035082F02LogH4_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 4 2 = q11EdgeS003G035082F02LogH4 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH4 = N3.frac (40329532024255386058421300) (355474030861341482639951259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39497114540149053626661251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92490831567370270195561 : Int) * (1 : Int) * (39497114540149053626661251 : Int) = (92490831567370270195561 : Int) * 3590646776377186693332841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH5) = N3.frac (92490831567370270195561) (39497114540149053626661251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39497114540149053626661251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355474030861341482639951259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39497114540149053626661251 + (92490831567370270195561 : Int) * 9) * (355474030861341482639951259 : Int) = (40329532024255386058421300 : Int) * 9 * 39497114540149053626661251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH5)) = N3.frac (40329532024255386058421300) (355474030861341482639951259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355474030861341482639951259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355474030861341482639951259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40329532024255386058421300 : Int) * 355474030861341482639951259 = (40329532024255386058421300 : Int) * 355474030861341482639951259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH5)) = q11EdgeS003G035082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 4 1 q11EdgeS003G035082F02LogH5 q11EdgeS003G035082F02LogH4 q11EdgeS003G035082F02LogH5_exact hBridge32
theorem q11EdgeS003G035082F02LogH3_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 3 3 = q11EdgeS003G035082F02LogH3 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH3 = N3.frac (1302492466673604264002107188151605923640813998941919) (8934671780986562603597406369484636086407323527977733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F02LogH4 = N3.frac (40329532024255386058421300) (355474030861341482639951259) := rfl
  have hInt19 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355474030861341482639951259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276381682998080371942486624212090869486760503996819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92490831567370270195561 : Int) * (40329532024255386058421300 : Int) * (1276381682998080371942486624212090869486760503996819 : Int) = (3730111953646270294231509134216436307721927849300 : Int) * 3590646776377186693332841 * 355474030861341482639951259 := rfl
  have hBridge23 : ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH4) = N3.frac (3730111953646270294231509134216436307721927849300) (1276381682998080371942486624212090869486760503996819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276381682998080371942486624212090869486760503996819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8934671780986562603597406369484636086407323527977733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1276381682998080371942486624212090869486760503996819 + (3730111953646270294231509134216436307721927849300 : Int) * 7) * (8934671780986562603597406369484636086407323527977733 : Int) = (1302492466673604264002107188151605923640813998941919 : Int) * 7 * 1276381682998080371942486624212090869486760503996819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH4)) = N3.frac (1302492466673604264002107188151605923640813998941919) (8934671780986562603597406369484636086407323527977733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8934671780986562603597406369484636086407323527977733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8934671780986562603597406369484636086407323527977733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1302492466673604264002107188151605923640813998941919 : Int) * 8934671780986562603597406369484636086407323527977733 = (1302492466673604264002107188151605923640813998941919 : Int) * 8934671780986562603597406369484636086407323527977733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH4)) = q11EdgeS003G035082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 3 2 q11EdgeS003G035082F02LogH4 q11EdgeS003G035082F02LogH3 q11EdgeS003G035082F02LogH4_exact hBridge32
theorem q11EdgeS003G035082F02LogH2_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 2 4 = q11EdgeS003G035082F02LogH2 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH2 = N3.frac (32683593485152003251448679408687592166844198831340146351760054677258658737248) (160406252141938092085068800493477987203093619908441345841868610291413028147265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F02LogH3 = N3.frac (1302492466673604264002107188151605923640813998941919) (8934671780986562603597406369484636086407323527977733) := rfl
  have hInt19 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8934671780986562603597406369484636086407323527977733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32081250428387618417013760098695597440618723981688269168373722058282605629453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92490831567370270195561 : Int) * (1302492466673604264002107188151605923640813998941919 : Int) * (32081250428387618417013760098695597440618723981688269168373722058282605629453 : Int) = (120468611352876966886983861998398945245094969930375436677266523795210621559 : Int) * 3590646776377186693332841 * 8934671780986562603597406369484636086407323527977733 := rfl
  have hBridge23 : ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH3) = N3.frac (120468611352876966886983861998398945245094969930375436677266523795210621559) (32081250428387618417013760098695597440618723981688269168373722058282605629453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32081250428387618417013760098695597440618723981688269168373722058282605629453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160406252141938092085068800493477987203093619908441345841868610291413028147265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32081250428387618417013760098695597440618723981688269168373722058282605629453 + (120468611352876966886983861998398945245094969930375436677266523795210621559 : Int) * 5) * (160406252141938092085068800493477987203093619908441345841868610291413028147265 : Int) = (32683593485152003251448679408687592166844198831340146351760054677258658737248 : Int) * 5 * 32081250428387618417013760098695597440618723981688269168373722058282605629453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH3)) = N3.frac (32683593485152003251448679408687592166844198831340146351760054677258658737248) (160406252141938092085068800493477987203093619908441345841868610291413028147265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160406252141938092085068800493477987203093619908441345841868610291413028147265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160406252141938092085068800493477987203093619908441345841868610291413028147265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32683593485152003251448679408687592166844198831340146351760054677258658737248 : Int) * 160406252141938092085068800493477987203093619908441345841868610291413028147265 = (32683593485152003251448679408687592166844198831340146351760054677258658737248 : Int) * 160406252141938092085068800493477987203093619908441345841868610291413028147265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH3)) = q11EdgeS003G035082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 2 3 q11EdgeS003G035082F02LogH3 q11EdgeS003G035082F02LogH2 q11EdgeS003G035082F02LogH3_exact hBridge32
theorem q11EdgeS003G035082F02LogH1_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 1 5 = q11EdgeS003G035082F02LogH1 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH1 = N3.frac (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083) (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F02LogH2 = N3.frac (32683593485152003251448679408687592166844198831340146351760054677258658737248) (160406252141938092085068800493477987203093619908441345841868610291413028147265) := rfl
  have hInt19 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160406252141938092085068800493477987203093619908441345841868610291413028147265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92490831567370270195561 : Int) * (32683593485152003251448679408687592166844198831340146351760054677258658737248 : Int) * (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) = (3022932740051594208673759613727230054007585304634511330347267434798417706701034293417637378274956128 : Int) * 3590646776377186693332841 * 160406252141938092085068800493477987203093619908441345841868610291413028147265 := rfl
  have hBridge23 : ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH2) = N3.frac (3022932740051594208673759613727230054007585304634511330347267434798417706701034293417637378274956128) (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 + (3022932740051594208673759613727230054007585304634511330347267434798417706701034293417637378274956128 : Int) * 3) * (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) = (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083 : Int) * 3 * 575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH2)) = N3.frac (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083) (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083 : Int) * 575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 = (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083 : Int) * 575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH2)) = q11EdgeS003G035082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 1 4 q11EdgeS003G035082F02LogH2 q11EdgeS003G035082F02LogH1 q11EdgeS003G035082F02LogH2_exact hBridge32
theorem q11EdgeS003G035082F02LogH0_exact : hsum (q11EdgeS003G035082F02LogY ^ 2) 0 6 = q11EdgeS003G035082F02LogH0 := by
  have hBridge1 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt2 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge6 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge8 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F02LogH0 = N3.frac (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028) (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F02LogH1 = N3.frac (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083) (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865) := rfl
  have hInt19 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92490831567370270195561 : Int) * (195010330128116997066065419334915675327692744716932925408192390409789037056384888283293306060344566083 : Int) * (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) = (18036667597776941219580242921797250994935645880000801472110956707201915156533760831813814459254249749570539951011596097757563 : Int) * 3590646776377186693332841 * 575962192164196208572174979163565335821055478236895242233535368924971858049051561969627006046208829865 := rfl
  have hBridge23 : ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH1) = N3.frac (18036667597776941219580242921797250994935645880000801472110956707201915156533760831813814459254249749570539951011596097757563) (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 + (18036667597776941219580242921797250994935645880000801472110956707201915156533760831813814459254249749570539951011596097757563 : Int) * 1) * (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) = (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028 : Int) * 1 * 2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH1)) = N3.frac (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028) (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028 : Int) * 2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 = (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028 : Int) * 2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F02LogY ^ 2) * q11EdgeS003G035082F02LogH1)) = q11EdgeS003G035082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 0 5 q11EdgeS003G035082F02LogH1 q11EdgeS003G035082F02LogH0 q11EdgeS003G035082F02LogH1_exact hBridge32
theorem q11EdgeS003G035082F02LogP0_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F02LogP0 := by
  have hBridge1 : q11EdgeS003G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082F02LogP1_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F02LogP1 := by
  have hBridge1 : q11EdgeS003G035082F02LogP1 = N3.frac (92490831567370270195561) (3590646776377186693332841) := rfl
  have hBridge2 : q11EdgeS003G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt4 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge8 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge10 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92490831567370270195561 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1 * 3590646776377186693332841 := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogP0 * (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92490831567370270195561 : Int) * 3590646776377186693332841 = (92490831567370270195561 : Int) * 3590646776377186693332841 := rfl
  have hBridge19 : (q11EdgeS003G035082F02LogP0 * (q11EdgeS003G035082F02LogY ^ 2)) = q11EdgeS003G035082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 0 q11EdgeS003G035082F02LogP0 q11EdgeS003G035082F02LogP1 q11EdgeS003G035082F02LogP0_exact hBridge19
theorem q11EdgeS003G035082F02LogP2_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F02LogP2 := by
  have hBridge1 : q11EdgeS003G035082F02LogP2 = N3.frac (8554553924023656872072962304165894781184104721) (12892744272707882544873602264768594641280409131281) := rfl
  have hBridge2 : q11EdgeS003G035082F02LogP1 = N3.frac (92490831567370270195561) (3590646776377186693332841) := rfl
  have hBridge3 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt4 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge8 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge10 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge9.trans hBridge8
  have hInt11 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12892744272707882544873602264768594641280409131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92490831567370270195561 : Int) * (92490831567370270195561 : Int) * (12892744272707882544873602264768594641280409131281 : Int) = (8554553924023656872072962304165894781184104721 : Int) * 3590646776377186693332841 * 3590646776377186693332841 := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogP1 * (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (8554553924023656872072962304165894781184104721) (12892744272707882544873602264768594641280409131281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12892744272707882544873602264768594641280409131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12892744272707882544873602264768594641280409131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8554553924023656872072962304165894781184104721 : Int) * 12892744272707882544873602264768594641280409131281 = (8554553924023656872072962304165894781184104721 : Int) * 12892744272707882544873602264768594641280409131281 := rfl
  have hBridge19 : (q11EdgeS003G035082F02LogP1 * (q11EdgeS003G035082F02LogY ^ 2)) = q11EdgeS003G035082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 1 q11EdgeS003G035082F02LogP1 q11EdgeS003G035082F02LogP2 q11EdgeS003G035082F02LogP1_exact hBridge19
theorem q11EdgeS003G035082F02LogP3_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F02LogP3 := by
  have hBridge1 : q11EdgeS003G035082F02LogP3 = N3.frac (791217806120858459032687781975360813944167437593316115565189373343481) (46293290661453994829745685568103315210128028833605006014969295899397699321) := rfl
  have hBridge2 : q11EdgeS003G035082F02LogP2 = N3.frac (8554553924023656872072962304165894781184104721) (12892744272707882544873602264768594641280409131281) := rfl
  have hBridge3 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt4 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge8 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge10 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge9.trans hBridge8
  have hInt11 : (12892744272707882544873602264768594641280409131281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46293290661453994829745685568103315210128028833605006014969295899397699321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8554553924023656872072962304165894781184104721 : Int) * (92490831567370270195561 : Int) * (46293290661453994829745685568103315210128028833605006014969295899397699321 : Int) = (791217806120858459032687781975360813944167437593316115565189373343481 : Int) * 12892744272707882544873602264768594641280409131281 * 3590646776377186693332841 := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogP2 * (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (791217806120858459032687781975360813944167437593316115565189373343481) (46293290661453994829745685568103315210128028833605006014969295899397699321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46293290661453994829745685568103315210128028833605006014969295899397699321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46293290661453994829745685568103315210128028833605006014969295899397699321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791217806120858459032687781975360813944167437593316115565189373343481 : Int) * 46293290661453994829745685568103315210128028833605006014969295899397699321 = (791217806120858459032687781975360813944167437593316115565189373343481 : Int) * 46293290661453994829745685568103315210128028833605006014969295899397699321 := rfl
  have hBridge19 : (q11EdgeS003G035082F02LogP2 * (q11EdgeS003G035082F02LogY ^ 2)) = q11EdgeS003G035082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 2 q11EdgeS003G035082F02LogP2 q11EdgeS003G035082F02LogP3 q11EdgeS003G035082F02LogP2_exact hBridge19
theorem q11EdgeS003G035082F02LogP4_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F02LogP4 := by
  have hBridge1 : q11EdgeS003G035082F02LogP4 = N3.frac (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841) (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961) := rfl
  have hBridge2 : q11EdgeS003G035082F02LogP3 = N3.frac (791217806120858459032687781975360813944167437593316115565189373343481) (46293290661453994829745685568103315210128028833605006014969295899397699321) := rfl
  have hBridge3 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt4 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge8 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge10 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge9.trans hBridge8
  have hInt11 : (46293290661453994829745685568103315210128028833605006014969295899397699321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (791217806120858459032687781975360813944167437593316115565189373343481 : Int) * (92490831567370270195561 : Int) * (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 : Int) = (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841 : Int) * 46293290661453994829745685568103315210128028833605006014969295899397699321 * 3590646776377186693332841 := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogP3 * (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841) (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841 : Int) * 166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 = (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841 : Int) * 166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 := rfl
  have hBridge19 : (q11EdgeS003G035082F02LogP3 * (q11EdgeS003G035082F02LogY ^ 2)) = q11EdgeS003G035082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 3 q11EdgeS003G035082F02LogP3 q11EdgeS003G035082F02LogP4 q11EdgeS003G035082F02LogP3_exact hBridge19
theorem q11EdgeS003G035082F02LogP5_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F02LogP5 := by
  have hBridge1 : q11EdgeS003G035082F02LogP5 = N3.frac (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801) (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201) := rfl
  have hBridge2 : q11EdgeS003G035082F02LogP4 = N3.frac (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841) (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961) := rfl
  have hBridge3 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt4 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge8 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge10 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge9.trans hBridge8
  have hInt11 : (166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73180392839028545751643211034409149998485487591952027702579642759666996353776616750294487841 : Int) * (92490831567370270195561 : Int) * (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 : Int) = (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801 : Int) * 166222854881441907235836934823539779457736068755236722145320452792199670432626713411147765092700961 * 3590646776377186693332841 := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogP4 * (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801) (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801 : Int) * 596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 = (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801 : Int) * 596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 := rfl
  have hBridge19 : (q11EdgeS003G035082F02LogP4 * (q11EdgeS003G035082F02LogY ^ 2)) = q11EdgeS003G035082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 4 q11EdgeS003G035082F02LogP4 q11EdgeS003G035082F02LogP5 q11EdgeS003G035082F02LogP4_exact hBridge19
theorem q11EdgeS003G035082F02LogP6_exact : (q11EdgeS003G035082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F02LogP6 := by
  have hBridge1 : q11EdgeS003G035082F02LogP6 = N3.frac (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361) (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041) := rfl
  have hBridge2 : q11EdgeS003G035082F02LogP5 = N3.frac (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801) (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201) := rfl
  have hBridge3 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hInt4 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge8 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge10 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge9.trans hBridge8
  have hInt11 : (596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6768515388108578687387923548891294901360368207031130423327904226154555874634755620657748714375500965164227406673801 : Int) * (92490831567370270195561 : Int) * (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 : Int) = (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361 : Int) * 596847558040262295436724722989357348397301752726119674263003383823886977436696648435194565031187529514888283198731653560201 * 3590646776377186693332841 := rfl
  have hBridge15 : (q11EdgeS003G035082F02LogP5 * (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361) (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361 : Int) * 2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 = (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361 : Int) * 2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 := rfl
  have hBridge19 : (q11EdgeS003G035082F02LogP5 * (q11EdgeS003G035082F02LogY ^ 2)) = q11EdgeS003G035082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02LogY ^ 2) 5 q11EdgeS003G035082F02LogP5 q11EdgeS003G035082F02LogP6 q11EdgeS003G035082F02LogP5_exact hBridge19
def q11EdgeS003G035082F02LogPositive : QI := ⟨((1727302687561 : Rat) / 549755813888), ((431825671917 : Rat) / 137438953472)⟩
theorem q11EdgeS003G035082F02LogPositive_exact : logPos q11EdgeS003G035082F02LogArgument q11EdgeS003G035082F02LogK = q11EdgeS003G035082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082F02LogArgument q11EdgeS003G035082F02LogK q11EdgeS003G035082F02LogDown q11EdgeS003G035082F02LogUp q11EdgeS003G035082F02LogY q11EdgeS003G035082F02LogH0 q11EdgeS003G035082F02LogP6 q11EdgeS003G035082F02LogPositive
    q11EdgeS003G035082F02LogDown_exact q11EdgeS003G035082F02LogUp_exact q11EdgeS003G035082F02LogY_exact q11EdgeS003G035082F02LogH0_exact q11EdgeS003G035082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02LogDown = N3.frac (795388574445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F02LogUp = N3.frac (397694287223) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082F02LogY = N3.frac (-304123053331) (1894900202221) := rfl
  have hBridge7 : q11EdgeS003G035082F02LogH0 = N3.frac (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028) (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465) := rfl
  have hBridge8 : q11EdgeS003G035082F02LogP6 = N3.frac (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361) (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795388574445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795388574444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894900202221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894900202220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304123053331 : Int) * 1 < (0 : Int) * 1894900202221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304123053330 rfl
  have hBridge16 : q11EdgeS003G035082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082F02LogY) = N3.frac (304123053331) (1894900202221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304123053331) (1894900202221))
  have hInt18 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304123053331 : Int) * (2086113456207285794907831408079920463191586219076005472793417681656970291974687647659762982292319039518658441234616775683854028 : Int) * (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) = (-634435193896645110795513139549046475337452998174536661944800435144321156554100572771297034806506551887199657693168687154648002553063167268 : Int) * 1894900202221 * 2068076788609508853688251165158123212196650573196004671321306724949768376818153886827949167833064789769087901283605179586096465 := rfl
  have hBridge22 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0) = N3.frac (-634435193896645110795513139549046475337452998174536661944800435144321156554100572771297034806506551887199657693168687154648002553063167268) (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-634435193896645110795513139549046475337452998174536661944800435144321156554100572771297034806506551887199657693168687154648002553063167268 : Int) * (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) = (-1268870387793290221591026279098092950674905996349073323889600870288642313108201145542594069613013103774399315386337374309296005106126334536 : Int) * 1 * 3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) = N3.frac (-1268870387793290221591026279098092950674905996349073323889600870288642313108201145542594069613013103774399315386337374309296005106126334536) (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4060901427201292792803794640209126814046330576111329174108771123484194697501586177022704189019231654894645300794666413065465665137963494458382658080862003572061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304123053331 : Int) * (626025616722704365599374985394858529450965391913475294850582980989429023324780075529174494457823639908172304638710442733026751172805197361 : Int) * (4060901427201292792803794640209126814046330576111329174108771123484194697501586177022704189019231654894645300794666413065465665137963494458382658080862003572061 : Int) = (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * 1894900202221 * 2143068760265863646145222572735275177025831971486918606814398403540944184415173497494276400986418054261544118407806873460526627830918933907923861041 := rfl
  have hBridge32 : ((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) = N3.frac (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491) (4060901427201292792803794640209126814046330576111329174108771123484194697501586177022704189019231654894645300794666413065465665137963494458382658080862003572061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894900202221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304123053331 : Int) * (-304123053331 : Int) * (3590646776377186693332841 : Int) = (92490831567370270195561 : Int) * 1894900202221 * 1894900202221 := rfl
  have hBridge37 : (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) = N3.frac (92490831567370270195561) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082F02LogY ^ 2) = (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogY) := pow_two q11EdgeS003G035082F02LogY
  have hBridge39 : (q11EdgeS003G035082F02LogY ^ 2) = N3.frac (92490831567370270195561) (3590646776377186693332841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3590646776377186693332841 - (92490831567370270195561 : Int) * 1) * (3590646776377186693332841 : Int) = (3498155944809816423137280 : Int) * 1 * 3590646776377186693332841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2)) = N3.frac (3498155944809816423137280) (3590646776377186693332841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4060901427201292792803794640209126814046330576111329174108771123484194697501586177022704189019231654894645300794666413065465665137963494458382658080862003572061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3590646776377186693332841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3956297389737621912449484922109844534670879060365833541866822861780770668800920621016281683391100785533955428559094277622099610329854149640434389197656036474880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3498155944809816423137280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * 3590646776377186693332841 * (3956297389737621912449484922109844534670879060365833541866822861780770668800920621016281683391100785533955428559094277622099610329854149640434389197656036474880 : Int) = (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * 4060901427201292792803794640209126814046330576111329174108771123484194697501586177022704189019231654894645300794666413065465665137963494458382658080862003572061 * (3498155944809816423137280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))) = N3.frac (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491) (3956297389737621912449484922109844534670879060365833541866822861780770668800920621016281683391100785533955428559094277622099610329854149640434389197656036474880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3956297389737621912449484922109844534670879060365833541866822861780770668800920621016281683391100785533955428559094277622099610329854149640434389197656036474880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * (1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 : Int) = (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * 1 * 3956297389737621912449484922109844534670879060365833541866822861780770668800920621016281683391100785533955428559094277622099610329854149640434389197656036474880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2)))) = N3.frac (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491) (1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G035082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G035082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397694287223 : Int) * 1099511627776 - (795388574445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G035082F02LogUp - q11EdgeS003G035082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795388574445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795388574445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795388574445 : Int) = (1 : Int) * 1099511627776 * (795388574445 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082F02LogUp - q11EdgeS003G035082F02LogDown) / q11EdgeS003G035082F02LogDown) = N3.frac (1) (795388574445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1268870387793290221591026279098092950674905996349073323889600870288642313108201145542594069613013103774399315386337374309296005106126334536 : Int) * 1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 - (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * 3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765) * (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 : Int) = (-147956883052387661581658016877733929424608813428471376614916991303033695342090466458090975790872279044883930099047780673258751695940925913045084829796501843579157 : Int) * 3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 * 1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) = N3.frac (-147956883052387661581658016877733929424608813428471376614916991303033695342090466458090975790872279044883930099047780673258751695940925913045084829796501843579157) (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-147956883052387661581658016877733929424608813428471376614916991303033695342090466458090975790872279044883930099047780673258751695940925913045084829796501843579157 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640) * (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 : Int) = (27384172002098946478431684956318755612496101889869657008744246785597063790594221910278613211285565248990755654685520122424068477259987522575343779241765829030015228836550904063 : Int) * 456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogK : Rat) * L2.lo)) = N3.frac (27384172002098946478431684956318755612496101889869657008744246785597063790594221910278613211285565248990755654685520122424068477259987522575343779241765829030015228836550904063) (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91390469702939066177583101700737408750897306294450754817123608107135802449301266345476106886334428145834370399715077813070500998619630856694034390465854442569728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1268870387793290221591026279098092950674905996349073323889600870288642313108201145542594069613013103774399315386337374309296005106126334536 : Int) * 1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 + (190388822021131185217725240463507906645416182034337163233394797603889082007841333844005342824401662769985625746375714662362916041976701833893383459491 : Int) * 3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765) * (91390469702939066177583101700737408750897306294450754817123608107135802449301266345476106886334428145834370399715077813070500998619630856694034390465854442569728 : Int) = (-29591376592885605161579081861428973666093632111657820103010644377841059769818742114093655910988362132002072379862884315686634304385851740330369716507551737058863 : Int) * 3918799124944714596257357034549966544232267264767984813956004752373283323299830728694178026361583138503639516037027940269617212608513248765 * 1978148694868810956224742461054922267335439530182916770933411430890385334400460310508140841695550392766977714279547138811049805164927074820217194598828018237440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) = N3.frac (-29591376592885605161579081861428973666093632111657820103010644377841059769818742114093655910988362132002072379862884315686634304385851740330369716507551737058863) (91390469702939066177583101700737408750897306294450754817123608107135802449301266345476106886334428145834370399715077813070500998619630856694034390465854442569728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91390469702939066177583101700737408750897306294450754817123608107135802449301266345476106886334428145834370399715077813070500998619630856694034390465854442569728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795388574445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29591376592885605161579081861428973666093632111657820103010644377841059769818742114093655910988362132002072379862884315686634304385851740330369716507551737058863 : Int) * 795388574445 + (1 : Int) * 91390469702939066177583101700737408750897306294450754817123608107135802449301266345476106886334428145834370399715077813070500998619630856694034390465854442569728) * (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 : Int) = (-147956882963853523780589392300246378561071675493401745623785471734836763474782838497671608654646904004989141190598622705742746262289920125418300012779776395734763 : Int) * 91390469702939066177583101700737408750897306294450754817123608107135802449301266345476106886334428145834370399715077813070500998619630856694034390465854442569728 * 795388574445 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogUp - q11EdgeS003G035082F02LogDown) / q11EdgeS003G035082F02LogDown)) = N3.frac (-147956882963853523780589392300246378561071675493401745623785471734836763474782838497671608654646904004989141190598622705742746262289920125418300012779776395734763) (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-147956882963853523780589392300246378561071675493401745623785471734836763474782838497671608654646904004989141190598622705742746262289920125418300012779776395734763 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640) * (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 : Int) = (27384172003787601145396280490072361026275870175193526069449507104840651298561898419431936617456561089035381730060266801180054971203085261469874024869783563924991746700046661377 : Int) * 456952348514695330887915508503687043754486531472253774085618040535679012246506331727380534431672140729171851998575389065352504993098154283470171952329272212848640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogUp - q11EdgeS003G035082F02LogDown) / q11EdgeS003G035082F02LogDown)) + ((q11EdgeS003G035082F02LogK : Rat) * L2.hi)) = N3.frac (27384172003787601145396280490072361026275870175193526069449507104840651298561898419431936617456561089035381730060266801180054971203085261469874024869783563924991746700046661377) (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3454605375122 : Int) * 8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 ≤ (27384172002098946478431684956318755612496101889869657008744246785597063790594221910278613211285565248990755654685520122424068477259987522575343779241765829030015228836550904063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2719534525668842787635849287979597080246355957326389228805660378113873757420143260757397718907191904470139059110185799489796259576232078126500247749943458545219171793542053888 rfl
  have hInt115 : (27384172002098946478431684956318755612496101889869657008744246785597063790594221910278613211285565248990755654685520122424068477259987522575343779241765829030015228836550904063 : Int) * 1099511627776 < ((3454605375122 : Int)+1) * 8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5996139846330808756704580180245634924958541569839095658996807741234251933927099699741040819294562488710171228338227840825307366543346365085439982664051754254780828206457946111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogK : Rat) * L2.lo))) = N3.frac (3454605375122) 1099511627776 := root129_rdn_cert (3454605375122 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3454605375336 : Int)-1) * 8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 < (27384172003787601145396280490072361026275870175193526069449507104840651298561898419431936617456561089035381730060266801180054971203085261469874024869783563924991746700046661377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2976334915524672122010612369804228144150864953403040304218268892402469672225374553822428568324846773606237795242549072419283507896000827310118256141030693533781065779539607551 rfl
  have hInt119 : (27384172003787601145396280490072361026275870175193526069449507104840651298561898419431936617456561089035381730060266801180054971203085261469874024869783563924991746700046661377 : Int) * 1099511627776 ≤ (3454605375336 : Int) * 8715674371999651544340429468225232005204897527165484887802468119348125691347242960498438538201754393180310287448413640315103626119578443211940230413995212800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5739339456474979422329817098421003861054032573762444583584199226945656019121868406676009969876907619574072492205864567895820118223577615901821974272964519266218934220460392448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogUp - q11EdgeS003G035082F02LogDown) / q11EdgeS003G035082F02LogDown)) + ((q11EdgeS003G035082F02LogK : Rat) * L2.hi))) = N3.frac (3454605375336) 1099511627776 := root129_rup_cert (3454605375336 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082F02LogPositive.lo = N3.frac (1727302687561) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G035082F02LogPositive.hi = N3.frac (431825671917) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3454605375122 : Int) * 549755813888 = (1727302687561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogK : Rat) * L2.lo))) = q11EdgeS003G035082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3454605375336 : Int) * 137438953472 = (431825671917 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082F02LogY * q11EdgeS003G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082F02LogY) * q11EdgeS003G035082F02LogP6) / ((1 : Rat) - (q11EdgeS003G035082F02LogY ^ 2))))) + ((q11EdgeS003G035082F02LogUp - q11EdgeS003G035082F02LogDown) / q11EdgeS003G035082F02LogDown)) + ((q11EdgeS003G035082F02LogK : Rat) * L2.hi))) = q11EdgeS003G035082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082F02LogValue : QI := ⟨((1727302687561 : Rat) / 549755813888), ((431825671917 : Rat) / 137438953472)⟩
theorem q11EdgeS003G035082F02LogValue_exact : logI q11EdgeS003G035082F02LogArgument = q11EdgeS003G035082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082F02LogArgument q11EdgeS003G035082F02LogK q11EdgeS003G035082F02LogPositive q11EdgeS003G035082F02LogValue q11EdgeS003G035082F02LogK_exact q11EdgeS003G035082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02LogArgument = N3.frac (636813526188698032196678352738138372071152201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (636813526188698032196678352738138372071152201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636813526188698032196678352738138372071152200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F02LogPositive.lo = N3.frac (1727302687561) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082F02LogPositive.hi = N3.frac (431825671917) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G035082F02LogValue.lo = N3.frac (1727302687561) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082F02LogValue.hi = N3.frac (431825671917) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1727302687561 : Int) * 549755813888 = (1727302687561 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082F02LogPositive.lo = q11EdgeS003G035082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (431825671917 : Int) * 137438953472 = (431825671917 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G035082F02LogPositive.hi = q11EdgeS003G035082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082F02AtanMagnitude : Rat := ((25107584569118029685149 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082F02AtanReduced : Rat := ((2534309233950000000000 : Rat) / 25107584569118029685149)
def q11EdgeS003G035082F02AtanRatio : Rat := ((2534309233950000000000 : Rat) / 25107584569118029685149)
def q11EdgeS003G035082F02AtanDown : Rat := ((6936406167 : Rat) / 68719476736)
def q11EdgeS003G035082F02AtanUp : Rat := ((110982498673 : Rat) / 1099511627776)
def q11EdgeS003G035082F02AtanIndex : Nat := 0
theorem q11EdgeS003G035082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082F02AtanArgument = q11EdgeS003G035082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082F02AtanArgument = N3.frac (25107584569118029685149) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (25107584569118029685149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25107584569118029685149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082F02AtanMagnitude = N3.frac (25107584569118029685149) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25107584569118029685149 : Int) * 2534309233950000000000 = (25107584569118029685149 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082F02AtanArgument = q11EdgeS003G035082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082F02AtanMagnitude = q11EdgeS003G035082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G035082F02AtanMagnitude = N3.frac (25107584569118029685149) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (25107584569118029685149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22573275335168029685148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (25107584569118029685149 : Int) = (2534309233950000000000 : Int) * 1 * (25107584569118029685149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082F02AtanMagnitude) = N3.frac (2534309233950000000000) (25107584569118029685149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082F02AtanReduced = N3.frac (2534309233950000000000) (25107584569118029685149) := rfl
  have hInt14 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 25107584569118029685149 = (2534309233950000000000 : Int) * 25107584569118029685149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082F02AtanMagnitude) = q11EdgeS003G035082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082F02AtanIndex_exact : atIdx q11EdgeS003G035082F02AtanReduced = q11EdgeS003G035082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G035082F02AtanReduced = N3.frac (2534309233950000000000) (25107584569118029685149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (25107584569118029685149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107584569118029685148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2534309233950000000000 : Int) * 8 < (1 : Int) * 25107584569118029685149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4833110697518029685148 rfl
  have hBridge13 : q11EdgeS003G035082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G035082F02AtanIndex]
theorem q11EdgeS003G035082F02AtanRatio_exact : (q11EdgeS003G035082F02AtanReduced - (q11EdgeS003G035082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082F02AtanReduced * ((q11EdgeS003G035082F02AtanIndex : Rat) / 4)) = q11EdgeS003G035082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G035082F02AtanReduced = N3.frac (2534309233950000000000) (25107584569118029685149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G035082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G035082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G035082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 1 - (0 : Int) * 25107584569118029685149) * (25107584569118029685149 : Int) = (2534309233950000000000 : Int) * 25107584569118029685149 * 1 := rfl
  have hBridge16 : (q11EdgeS003G035082F02AtanReduced - ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2534309233950000000000) (25107584569118029685149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25107584569118029685149 * 1 := rfl
  have hBridge22 : (q11EdgeS003G035082F02AtanReduced * ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082F02AtanReduced * ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2534309233950000000000 : Int) * 1 * (25107584569118029685149 : Int) = (2534309233950000000000 : Int) * 25107584569118029685149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F02AtanReduced - ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F02AtanReduced * ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2534309233950000000000) (25107584569118029685149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082F02AtanRatio = N3.frac (2534309233950000000000) (25107584569118029685149) := rfl
  have hInt35 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25107584569118029685149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2534309233950000000000 : Int) * 25107584569118029685149 = (2534309233950000000000 : Int) * 25107584569118029685149 := rfl
  have hBridge38 : ((q11EdgeS003G035082F02AtanReduced - ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F02AtanReduced * ((q11EdgeS003G035082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082F02AtanDown_exact : rdn q11EdgeS003G035082F02AtanRatio = q11EdgeS003G035082F02AtanDown := by
  have hBridge1 : q11EdgeS003G035082F02AtanRatio = N3.frac (2534309233950000000000) (25107584569118029685149) := rfl
  have hInt2 : 0 < (25107584569118029685149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110982498672 : Int) * 25107584569118029685149 ≤ (2534309233950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8842680451894529377872 rfl
  have hInt4 : (2534309233950000000000 : Int) * 1099511627776 < ((110982498672 : Int)+1) * 25107584569118029685149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16264904117223500307276 rfl
  have hBridge5 : (rdn q11EdgeS003G035082F02AtanRatio) = N3.frac (110982498672) 1099511627776 := root129_rdn_cert (110982498672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110982498672 : Int) * 68719476736 = (6936406167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082F02AtanRatio) = q11EdgeS003G035082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082F02AtanUp_exact : rup q11EdgeS003G035082F02AtanRatio = q11EdgeS003G035082F02AtanUp := by
  have hBridge1 : q11EdgeS003G035082F02AtanRatio = N3.frac (2534309233950000000000) (25107584569118029685149) := rfl
  have hInt2 : 0 < (25107584569118029685149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110982498673 : Int)-1) * 25107584569118029685149 < (2534309233950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8842680451894529377871 rfl
  have hInt4 : (2534309233950000000000 : Int) * 1099511627776 ≤ (110982498673 : Int) * 25107584569118029685149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16264904117223500307277 rfl
  have hBridge5 : (rup q11EdgeS003G035082F02AtanRatio) = N3.frac (110982498673) 1099511627776 := root129_rup_cert (110982498673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F02AtanUp = N3.frac (110982498673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110982498673 : Int) * 1099511627776 = (110982498673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082F02AtanRatio) = q11EdgeS003G035082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082F02AtanH0 : Rat := ((901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397 : Rat) / (385 * 2 ^ 360))
def q11EdgeS003G035082F02AtanH1 : Rat := ((190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS003G035082F02AtanH2 : Rat := ((8050496742369979399406023136605197544436892065694257704567685779277 : Rat) / (385 * 2 ^ 216))
def q11EdgeS003G035082F02AtanH3 : Rat := ((243380488205459016322304752928918093821666791 : Rat) / (77 * 2 ^ 144))
def q11EdgeS003G035082F02AtanH4 : Rat := ((51513007736943736663655 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G035082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F02AtanP1 : Rat := ((48113730513595631889 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G035082F02AtanP2 : Rat := ((2314931063934903387553945035461193708321 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G035082F02AtanP3 : Rat := ((111379969367715161725977635963955358122321642493355152248369 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G035082F02AtanP4 : Rat := ((5358905830770783755379154245627349641940754262702889121462011909064875624639041 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G035082F02AtanP5 : Rat := ((257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G035082F02AtanP6 : Rat := ((12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G035082F02AtanH6_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 6 0 = q11EdgeS003G035082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082F02AtanH5_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 5 1 = q11EdgeS003G035082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48113730513595631889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH6)) = q11EdgeS003G035082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F02AtanDown ^ 2) 5 0 q11EdgeS003G035082F02AtanH6 q11EdgeS003G035082F02AtanH5 q11EdgeS003G035082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdb7a9651b6e6216 : q11EdgeS003G035082F02AtanH4 = N3.frac (51513007736943736663655) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanH4_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 4 2 = q11EdgeS003G035082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH4 = N3.frac (51513007736943736663655) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fdb7a9651b6e6216
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48113730513595631889 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-48113730513595631889 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH5) = N3.frac (-48113730513595631889) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-48113730513595631889 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51513007736943736663655 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH5)) = N3.frac (51513007736943736663655) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51513007736943736663655 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51513007736943736663655 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH5)) = q11EdgeS003G035082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F02AtanDown ^ 2) 4 1 q11EdgeS003G035082F02AtanH5 q11EdgeS003G035082F02AtanH4 q11EdgeS003G035082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b51e55c25a94eedb : q11EdgeS003G035082F02AtanH3 = N3.frac (243380488205459016322304752928918093821666791) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanH3_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 3 3 = q11EdgeS003G035082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH3 = N3.frac (243380488205459016322304752928918093821666791) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b51e55c25a94eedb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F02AtanH4 = N3.frac (51513007736943736663655) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fdb7a9651b6e6216
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48113730513595631889 : Int) * (51513007736943736663655 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-275386996911119747798306867173411820588255 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH4) = N3.frac (-275386996911119747798306867173411820588255) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-275386996911119747798306867173411820588255 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (243380488205459016322304752928918093821666791 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH4)) = N3.frac (243380488205459016322304752928918093821666791) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (243380488205459016322304752928918093821666791 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (243380488205459016322304752928918093821666791 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH4)) = q11EdgeS003G035082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F02AtanDown ^ 2) 3 2 q11EdgeS003G035082F02AtanH4 q11EdgeS003G035082F02AtanH3 q11EdgeS003G035082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a446ac47185cd49e : q11EdgeS003G035082F02AtanH2 = N3.frac (8050496742369979399406023136605197544436892065694257704567685779277) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanH2_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 2 4 = q11EdgeS003G035082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH2 = N3.frac (8050496742369979399406023136605197544436892065694257704567685779277) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a446ac47185cd49e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F02AtanH3 = N3.frac (243380488205459016322304752928918093821666791) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b51e55c25a94eedb
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-48113730513595631889 : Int) * (243380488205459016322304752928918093821666791 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-11709943221784795266732999007485148823606056029604772402851898199 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH3) = N3.frac (-11709943221784795266732999007485148823606056029604772402851898199) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-11709943221784795266732999007485148823606056029604772402851898199 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8050496742369979399406023136605197544436892065694257704567685779277 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH3)) = N3.frac (8050496742369979399406023136605197544436892065694257704567685779277) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8050496742369979399406023136605197544436892065694257704567685779277 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8050496742369979399406023136605197544436892065694257704567685779277 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH3)) = q11EdgeS003G035082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F02AtanDown ^ 2) 2 3 q11EdgeS003G035082F02AtanH3 q11EdgeS003G035082F02AtanH2 q11EdgeS003G035082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c172090071170aa9 : q11EdgeS003G035082F02AtanH1 = N3.frac (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanH1_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 1 5 = q11EdgeS003G035082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH1 = N3.frac (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c172090071170aa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F02AtanH2 = N3.frac (8050496742369979399406023136605197544436892065694257704567685779277) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a446ac47185cd49e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-48113730513595631889 : Int) * (8050496742369979399406023136605197544436892065694257704567685779277 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-387339430762968710346429166630224755366999826044692514911522185565220432588170196564253 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH2) = N3.frac (-387339430762968710346429166630224755366999826044692514911522185565220432588170196564253) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-387339430762968710346429166630224755366999826044692514911522185565220432588170196564253 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH2)) = N3.frac (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH2)) = q11EdgeS003G035082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F02AtanDown ^ 2) 1 4 q11EdgeS003G035082F02AtanH2 q11EdgeS003G035082F02AtanH1 q11EdgeS003G035082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f62b8ba758f89f0 : q11EdgeS003G035082F02AtanH0 = N3.frac (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanH0_exact : hsum (-q11EdgeS003G035082F02AtanDown ^ 2) 0 6 = q11EdgeS003G035082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge8 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (-48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F02AtanH0 = N3.frac (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7f62b8ba758f89f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F02AtanH1 = N3.frac (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c172090071170aa9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-48113730513595631889 : Int) * (190307427725478951098782878036635349172574618578844793669844064547170745052060838990533801 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-3052133430773090656562534212408642134194910150972712217513845812082178355511317534317374220067475471335993363 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH1) = N3.frac (-3052133430773090656562534212408642134194910150972712217513845812082178355511317534317374220067475471335993363) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-3052133430773090656562534212408642134194910150972712217513845812082178355511317534317374220067475471335993363 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH1)) = N3.frac (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F02AtanDown ^ 2)) * q11EdgeS003G035082F02AtanH1)) = q11EdgeS003G035082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F02AtanDown ^ 2) 0 5 q11EdgeS003G035082F02AtanH1 q11EdgeS003G035082F02AtanH0 q11EdgeS003G035082F02AtanH1_exact hBridge33
theorem q11EdgeS003G035082F02AtanP0_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bcb42784b2352d9d : q11EdgeS003G035082F02AtanP1 = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanP1_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP1 = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bcb42784b2352d9d
  have hBridge2 : q11EdgeS003G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge10 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48113730513595631889 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02AtanP0 * (q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48113730513595631889 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (48113730513595631889 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F02AtanP0 * (q11EdgeS003G035082F02AtanDown ^ 2)) = q11EdgeS003G035082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02AtanDown ^ 2) 0 q11EdgeS003G035082F02AtanP0 q11EdgeS003G035082F02AtanP1 q11EdgeS003G035082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c9b99759a870d78 : q11EdgeS003G035082F02AtanP2 = N3.frac (2314931063934903387553945035461193708321) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanP2_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP2 = N3.frac (2314931063934903387553945035461193708321) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8c9b99759a870d78
  have hBridge2 : q11EdgeS003G035082F02AtanP1 = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bcb42784b2352d9d
  have hBridge3 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge10 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48113730513595631889 : Int) * (48113730513595631889 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2314931063934903387553945035461193708321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02AtanP1 * (q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (2314931063934903387553945035461193708321) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2314931063934903387553945035461193708321 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2314931063934903387553945035461193708321 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F02AtanP1 * (q11EdgeS003G035082F02AtanDown ^ 2)) = q11EdgeS003G035082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02AtanDown ^ 2) 1 q11EdgeS003G035082F02AtanP1 q11EdgeS003G035082F02AtanP2 q11EdgeS003G035082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_134b29906d5ee0a6 : q11EdgeS003G035082F02AtanP3 = N3.frac (111379969367715161725977635963955358122321642493355152248369) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanP3_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP3 = N3.frac (111379969367715161725977635963955358122321642493355152248369) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_134b29906d5ee0a6
  have hBridge2 : q11EdgeS003G035082F02AtanP2 = N3.frac (2314931063934903387553945035461193708321) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8c9b99759a870d78
  have hBridge3 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge10 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2314931063934903387553945035461193708321 : Int) * (48113730513595631889 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (111379969367715161725977635963955358122321642493355152248369 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02AtanP2 * (q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (111379969367715161725977635963955358122321642493355152248369) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111379969367715161725977635963955358122321642493355152248369 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (111379969367715161725977635963955358122321642493355152248369 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F02AtanP2 * (q11EdgeS003G035082F02AtanDown ^ 2)) = q11EdgeS003G035082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02AtanDown ^ 2) 2 q11EdgeS003G035082F02AtanP2 q11EdgeS003G035082F02AtanP3 q11EdgeS003G035082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_804f411e3a929135 : q11EdgeS003G035082F02AtanP4 = N3.frac (5358905830770783755379154245627349641940754262702889121462011909064875624639041) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanP4_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP4 = N3.frac (5358905830770783755379154245627349641940754262702889121462011909064875624639041) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_804f411e3a929135
  have hBridge2 : q11EdgeS003G035082F02AtanP3 = N3.frac (111379969367715161725977635963955358122321642493355152248369) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_134b29906d5ee0a6
  have hBridge3 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge10 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111379969367715161725977635963955358122321642493355152248369 : Int) * (48113730513595631889 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (5358905830770783755379154245627349641940754262702889121462011909064875624639041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02AtanP3 * (q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (5358905830770783755379154245627349641940754262702889121462011909064875624639041) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5358905830770783755379154245627349641940754262702889121462011909064875624639041 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (5358905830770783755379154245627349641940754262702889121462011909064875624639041 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F02AtanP3 * (q11EdgeS003G035082F02AtanDown ^ 2)) = q11EdgeS003G035082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02AtanDown ^ 2) 3 q11EdgeS003G035082F02AtanP3 q11EdgeS003G035082F02AtanP4 q11EdgeS003G035082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8a125c6737f3366 : q11EdgeS003G035082F02AtanP5 = N3.frac (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanP5_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP5 = N3.frac (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c8a125c6737f3366
  have hBridge2 : q11EdgeS003G035082F02AtanP4 = N3.frac (5358905830770783755379154245627349641940754262702889121462011909064875624639041) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_804f411e3a929135
  have hBridge3 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge10 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5358905830770783755379154245627349641940754262702889121462011909064875624639041 : Int) * (48113730513595631889 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02AtanP4 * (q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F02AtanP4 * (q11EdgeS003G035082F02AtanDown ^ 2)) = q11EdgeS003G035082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02AtanDown ^ 2) 4 q11EdgeS003G035082F02AtanP4 q11EdgeS003G035082F02AtanP5 q11EdgeS003G035082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c001899556334adc : q11EdgeS003G035082F02AtanP6 = N3.frac (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanP6_exact : (q11EdgeS003G035082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G035082F02AtanP6 = N3.frac (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c001899556334adc
  have hBridge2 : q11EdgeS003G035082F02AtanP5 = N3.frac (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c8a125c6737f3366
  have hBridge3 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6936406167 : Int) * (6936406167 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48113730513595631889 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F02AtanDown ^ 2) = (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanDown) := pow_two q11EdgeS003G035082F02AtanDown
  have hBridge10 : (q11EdgeS003G035082F02AtanDown ^ 2) = N3.frac (48113730513595631889) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (257836950989441807883065857766201108849309881164935459264121089652718056232882169664611839933978449 : Int) * (48113730513595631889 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F02AtanP5 * (q11EdgeS003G035082F02AtanDown ^ 2)) = N3.frac (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F02AtanP5 * (q11EdgeS003G035082F02AtanDown ^ 2)) = q11EdgeS003G035082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F02AtanDown ^ 2) 5 q11EdgeS003G035082F02AtanP5 q11EdgeS003G035082F02AtanP6 q11EdgeS003G035082F02AtanP5_exact hBridge19
def q11EdgeS003G035082F02AtanSeries : QI := ⟨((383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Rat) / (5005 * 2 ^ 468)), ((383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS003G035082F02AtanShifted : QI := ⟨((383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Rat) / (5005 * 2 ^ 468)), ((383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS003G035082F02AtanPositive : QI := ⟨((106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613 : Rat) / (95462799072265625 * 2 ^ 468)), ((106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS003G035082F02AtanValue : QI := ⟨((404125238577 : Rat) / 274877906944), ((808250477155 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_961ba9d270586b96 : q11EdgeS003G035082F02AtanSeries.lo = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_606f9e56abcde954 : q11EdgeS003G035082F02AtanSeries.hi = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanSeries_exact : atser q11EdgeS003G035082F02AtanRatio = q11EdgeS003G035082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082F02AtanRatio q11EdgeS003G035082F02AtanDown q11EdgeS003G035082F02AtanUp q11EdgeS003G035082F02AtanH0 q11EdgeS003G035082F02AtanP6 q11EdgeS003G035082F02AtanSeries
    q11EdgeS003G035082F02AtanDown_exact q11EdgeS003G035082F02AtanUp_exact q11EdgeS003G035082F02AtanH0_exact q11EdgeS003G035082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02AtanDown = N3.frac (6936406167) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G035082F02AtanUp = N3.frac (110982498673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082F02AtanH0 = N3.frac (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7f62b8ba758f89f0
  have hBridge7 : q11EdgeS003G035082F02AtanP6 = N3.frac (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c001899556334adc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6936406167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6936406167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6936406167 : Int) * (901136760937152702080887495551486113405442871178730438004793178227818296313612933199206740158068475195958972397 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (6250650585874870702134581756976513343040375303010332369407058577018968961505178115893936671940392726157536349613533572299 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanH0) = N3.frac (6250650585874870702134581756976513343040375303010332369407058577018968961505178115893936671940392726157536349613533572299) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6936406167 : Int) * (12405497576353167762953191339879153918910162835215568252936447425515360310112659490344277489964282053807355555863160161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) = N3.frac (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) / (13 : Rat)) = N3.frac (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6250650585874870702134581756976513343040375303010332369407058577018968961505178115893936671940392726157536349613533572299 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanH0) - ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) / (13 : Rat))) = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6250650585874870702134581756976513343040375303010332369407058577018968961505178115893936671940392726157536349613533572299 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (86049569893319666240934110542268756277870671409163472404077789781416018408292483753595123334547526647756766907650937148869112887 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (383732216697278134470781273621916564073920545524240067812722487426457335572492925601532790357362988522306027247284637295911361494779558181553847 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanH0) + ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) / (13 : Rat))) = N3.frac (383732216697278134470781273621916564073920545524240067812722487426457335572492925601532790357362988522306027247284637295911361494779558181553847) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((110982498673 : Int) * 68719476736 - (6936406167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G035082F02AtanUp - q11EdgeS003G035082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((383732216697278134470781273621916564073920545524240067812722487426457335572492925601532790357362988522306027247284637295911361494779558181553847 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanH0) + ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F02AtanUp - q11EdgeS003G035082F02AtanDown)) = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082F02AtanSeries.lo = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_961ba9d270586b96
  have hBridge52 : q11EdgeS003G035082F02AtanSeries.hi = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_606f9e56abcde954
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanH0) - ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) / (13 : Rat))) = q11EdgeS003G035082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanH0) + ((q11EdgeS003G035082F02AtanDown * q11EdgeS003G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F02AtanUp - q11EdgeS003G035082F02AtanDown)) = q11EdgeS003G035082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_36a5879547e9d1b9 : q11EdgeS003G035082F02AtanShifted.lo = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04eaca472881066a : q11EdgeS003G035082F02AtanShifted.hi = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanShifted_exact : atanS q11EdgeS003G035082F02AtanReduced = q11EdgeS003G035082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082F02AtanReduced q11EdgeS003G035082F02AtanRatio q11EdgeS003G035082F02AtanIndex q11EdgeS003G035082F02AtanSeries q11EdgeS003G035082F02AtanShifted
    q11EdgeS003G035082F02AtanIndex_exact q11EdgeS003G035082F02AtanRatio_exact q11EdgeS003G035082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02AtanSeries.lo = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_961ba9d270586b96
  have hBridge5 : q11EdgeS003G035082F02AtanSeries.hi = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_606f9e56abcde954
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G035082F02AtanSeries.lo) = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G035082F02AtanSeries.hi) = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G035082F02AtanShifted.lo = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36a5879547e9d1b9
  have hBridge17 : q11EdgeS003G035082F02AtanShifted.hi = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_04eaca472881066a
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G035082F02AtanSeries.lo) = q11EdgeS003G035082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G035082F02AtanSeries.hi) = q11EdgeS003G035082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G035082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_198606e2596a1445 : q11EdgeS003G035082F02AtanPositive.lo = N3.frac (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a8b2674da7f78d2 : q11EdgeS003G035082F02AtanPositive.hi = N3.frac (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F02AtanPositive_exact : atanP q11EdgeS003G035082F02AtanMagnitude = q11EdgeS003G035082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082F02AtanMagnitude q11EdgeS003G035082F02AtanReduced q11EdgeS003G035082F02AtanShifted q11EdgeS003G035082F02AtanPositive
    q11EdgeS003G035082F02AtanReduced_exact q11EdgeS003G035082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02AtanMagnitude = N3.frac (25107584569118029685149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (25107584569118029685149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22573275335168029685148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082F02AtanShifted.lo = N3.frac (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36a5879547e9d1b9
  have hBridge24 : q11EdgeS003G035082F02AtanShifted.hi = N3.frac (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_04eaca472881066a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (383732216700747437425549943214964054821829579008164909703286477916139398147736970512924579418191756497943831894378998048626817714030562096531127 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F02AtanShifted.hi) = N3.frac (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (383732216697211876301963417478911044808802998581906107395737431552706195674361235267358405144872720277338425651765864585392470273174928964630857 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F02AtanShifted.lo) = N3.frac (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082F02AtanPositive.lo = N3.frac (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_198606e2596a1445
  have hBridge46 : q11EdgeS003G035082F02AtanPositive.hi = N3.frac (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a8b2674da7f78d2
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F02AtanShifted.hi) = q11EdgeS003G035082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F02AtanShifted.lo) = q11EdgeS003G035082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082F02AtanValue_exact : atanI q11EdgeS003G035082F02AtanArgument = q11EdgeS003G035082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082F02AtanArgument q11EdgeS003G035082F02AtanMagnitude q11EdgeS003G035082F02AtanPositive q11EdgeS003G035082F02AtanValue
    q11EdgeS003G035082F02AtanMagnitude_exact q11EdgeS003G035082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02AtanArgument = N3.frac (25107584569118029685149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (25107584569118029685149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25107584569118029685149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F02AtanPositive.lo = N3.frac (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_198606e2596a1445
  have hBridge10 : q11EdgeS003G035082F02AtanPositive.hi = N3.frac (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a8b2674da7f78d2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1616500954308 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28465578974181851459316206036530311235162076605210674187540876969036595715465815696887815605025246772907261332517253363806481633885428241416424389566621810688 rfl
  have hInt13 : (106966620200509565374742056769851116188567741578270827565888124554822904437189999538392406834968499830536788535369442617703481107742887747259190970768228384613 : Int) * 1099511627776 < ((1616500954308 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44290977327808398284671107133058942653637423599589863646636291968945397024685316428063908571422486139725067080269991047340331989138898824183575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS003G035082F02AtanPositive.lo) = N3.frac (1616500954308) 1099511627776 := root129_rdn_cert (1616500954308 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1616500954310 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29855113886692296174366766037789539146196386592177495968407805982785365115290248819830655284502783358680212887384696026235983127518209714052273809290969481215 rfl
  have hInt17 : (106966620200577000851858817413453142976171394354031241835888095993137732063673502403604742913196367235481566043630624410151209008062889969908115613529346113691 : Int) * 1099511627776 ≤ (1616500954310 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42901442415297953569620547131799714742603113612623041865769362955196627624860883305121068891944949553952115525402548384910830495506117351547726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS003G035082F02AtanPositive.hi) = N3.frac (1616500954310) 1099511627776 := root129_rup_cert (1616500954310 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082F02AtanValue.lo = N3.frac (404125238577) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G035082F02AtanValue.hi = N3.frac (808250477155) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616500954308 : Int) * 274877906944 = (404125238577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082F02AtanPositive.lo) = q11EdgeS003G035082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616500954310 : Int) * 549755813888 = (808250477155 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082F02AtanPositive.hi) = q11EdgeS003G035082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082F02 : EV := ⟨⟨((1893157104823 : Rat) / 549755813888), ((236644638135 : Rat) / 68719476736)⟩, ⟨((1727302687561 : Rat) / 1099511627776), ((431825671917 : Rat) / 274877906944)⟩, ⟨((404125238577 : Rat) / 274877906944), ((808250477155 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G035082F02AtU_exact : edge q11EdgeS003G035082F02U q11EdgeS003G035082Y = q11EdgeS003G035082F02 := by
  refine q11Edge082_exact q11EdgeS003G035082F02U q11EdgeS003G035082Y q11EdgeS003G035082F02LogArgument q11EdgeS003G035082F02AtanArgument q11EdgeS003G035082F02LogValue q11EdgeS003G035082F02AtanValue q11EdgeS003G035082F02
    q11EdgeS003G035082F02LogArgument_exact q11EdgeS003G035082F02AtanArgument_exact q11EdgeS003G035082F02LogValue_exact q11EdgeS003G035082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F02U = N3.frac (25107584569118029685149) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (25107584569118029685149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25107584569118029685149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082F02LogValue.lo = N3.frac (1727302687561) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082F02LogValue.hi = N3.frac (431825671917) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1727302687561 : Int) * (1099511627776 : Int) = (1727302687561 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) = N3.frac (1727302687561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (431825671917 : Int) * (274877906944 : Int) = (431825671917 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) = N3.frac (431825671917) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082F02AtanValue.lo = N3.frac (404125238577) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G035082F02AtanValue.hi = N3.frac (808250477155) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1727302687561 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (627791059785 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) - (1 : Rat)) = N3.frac (627791059785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25107584569118029685149 : Int) * (627791059785 : Int) * (1153376801536636003046052069376000 : Int) = (3152463425057624087758156117126593 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) - (1 : Rat))) = N3.frac (3152463425057624087758156117126593) (1153376801536636003046052069376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (404125238577 : Int) * (2252689065501242193449320448 : Int) = (1600278630934277903264296875 : Int) * 1048990090145376601 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.lo) = N3.frac (1600278630934277903264296875) (2252689065501242193449320448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2252689065501242193449320448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3152463425057624087758156117126593 : Int) * 2252689065501242193449320448 + (1600278630934277903264296875 : Int) * 1153376801536636003046052069376000) * (1153376801536636003046052069376000 : Int) = (3971806084095974374229476117126593 : Int) * 1153376801536636003046052069376000 * 2252689065501242193449320448 := rfl
  have hBridge57 : ((q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.lo)) = N3.frac (3971806084095974374229476117126593) (1153376801536636003046052069376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((431825671917 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (156947764973 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) - (1 : Rat)) = N3.frac (156947764973) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25107584569118029685149 : Int) * (156947764973 : Int) * (1441721001920795003807565086720000 : Int) = (3940579281993657996921602440485977 : Int) * 5244950450726883005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) - (1 : Rat))) = N3.frac (3940579281993657996921602440485977) (1441721001920795003807565086720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (808250477155 : Int) * (4505378131002484386898640896 : Int) = (3200557261872515664706640625 : Int) * 1048990090145376601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.hi) = N3.frac (3200557261872515664706640625) (4505378131002484386898640896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4505378131002484386898640896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3940579281993657996921602440485977 : Int) * 4505378131002484386898640896 + (3200557261872515664706640625 : Int) * 1441721001920795003807565086720000) * (1441721001920795003807565086720000 : Int) = (4964757605792863009627727440485977 : Int) * 1441721001920795003807565086720000 * 4505378131002484386898640896 := rfl
  have hBridge77 : ((q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.hi)) = N3.frac (4964757605792863009627727440485977) (1441721001920795003807565086720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1153376801536636003046052069376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3786314209646 : Int) * 1153376801536636003046052069376000 ≤ (3971806084095974374229476117126593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 765783430933181701624100886151168 rfl
  have hInt80 : (3971806084095974374229476117126593 : Int) * 1099511627776 < ((3786314209646 : Int)+1) * 1153376801536636003046052069376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387593370603454301421951183224831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.lo))) = N3.frac (3786314209646) 1099511627776 := root129_rdn_cert (3786314209646 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1441721001920795003807565086720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3786314210160 : Int)-1) * 1441721001920795003807565086720000 < (4964757605792863009627727440485977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210278080166758919177595783217151 rfl
  have hInt84 : (4964757605792863009627727440485977 : Int) * 1099511627776 ≤ (3786314210160 : Int) * 1441721001920795003807565086720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231442921754036084629969303502848 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.hi))) = N3.frac (3786314210160) 1099511627776 := root129_rup_cert (3786314210160 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082F02.g.lo = N3.frac (1893157104823) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3786314209646 : Int) * 549755813888 = (1893157104823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.lo))) = q11EdgeS003G035082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082F02.g.hi = N3.frac (236644638135) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3786314210160 : Int) * 68719476736 = (236644638135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F02AtanValue.hi))) = q11EdgeS003G035082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082F02.l.lo = N3.frac (1727302687561) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1727302687561 : Int) * 1099511627776 = (1727302687561 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.lo) = q11EdgeS003G035082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082F02.l.hi = N3.frac (431825671917) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (431825671917 : Int) * 274877906944 = (431825671917 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F02LogValue.hi) = q11EdgeS003G035082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082F02.a.lo = N3.frac (404125238577) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404125238577 : Int) * 274877906944 = (404125238577 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G035082F02AtanValue.lo = q11EdgeS003G035082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082F02.a.hi = N3.frac (808250477155) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (808250477155 : Int) * 549755813888 = (808250477155 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G035082F02AtanValue.hi = q11EdgeS003G035082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082F02_exact : edge (q11EdgeS003G035082X + frequencyEdge 2) q11EdgeS003G035082Y = q11EdgeS003G035082F02 := by
  rw [q11EdgeS003G035082F02U_exact]
  exact q11EdgeS003G035082F02AtU_exact

end Li2Lean.P0.Q11Data
end
