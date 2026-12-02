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
def q11EdgeS003G035082F00U : Rat := ((14617683667664263675149 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082F00LogArgument : Rat := ((220099399101182795271657608412888456200172201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082F00AtanArgument : Rat := ((4872561222554754558383 : Rat) / 844769744650000000000)
theorem q11EdgeS003G035082F00U_exact : q11EdgeS003G035082X + frequencyEdge 0 = q11EdgeS003G035082F00U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 2 + (1 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (14617683667664263675149 : Int) * 5244950450726883005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G035082X + frequencyEdge 0) = N3.frac (14617683667664263675149) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082F00U = N3.frac (14617683667664263675149) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14617683667664263675149 : Int) * 5244950450726883005000 = (14617683667664263675149 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X + frequencyEdge 0) = q11EdgeS003G035082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082F00LogArgument_exact : q11EdgeS003G035082F00U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082F00LogArgument := by
  have hBridge1 : q11EdgeS003G035082F00U = N3.frac (14617683667664263675149) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14617683667664263675149 : Int) * (14617683667664263675149 : Int) * (27509505230580133188872563402957830025000000 : Int) = (213676675807898559439055108412888456200172201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082F00U * q11EdgeS003G035082F00U) = N3.frac (213676675807898559439055108412888456200172201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00U ^ 2) = (q11EdgeS003G035082F00U * q11EdgeS003G035082F00U) := pow_two q11EdgeS003G035082F00U
  have hBridge8 : (q11EdgeS003G035082F00U ^ 2) = N3.frac (213676675807898559439055108412888456200172201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((213676675807898559439055108412888456200172201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (220099399101182795271657608412888456200172201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082F00U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (220099399101182795271657608412888456200172201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082F00LogArgument = N3.frac (220099399101182795271657608412888456200172201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220099399101182795271657608412888456200172201 : Int) * 27509505230580133188872563402957830025000000 = (220099399101182795271657608412888456200172201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082F00U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082F00AtanArgument_exact : q11EdgeS003G035082F00U / q11EdgeS003G035082Y = q11EdgeS003G035082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G035082F00U = N3.frac (14617683667664263675149) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14617683667664263675149 : Int) * 1048990090145376601 * (844769744650000000000 : Int) = (4872561222554754558383 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082F00U / q11EdgeS003G035082Y) = N3.frac (4872561222554754558383) (844769744650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082F00AtanArgument = N3.frac (4872561222554754558383) (844769744650000000000) := rfl
  have hInt10 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872561222554754558383 : Int) * 844769744650000000000 = (4872561222554754558383 : Int) * 844769744650000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082F00U / q11EdgeS003G035082Y) = q11EdgeS003G035082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082F00LogK : Int := 3
def q11EdgeS003G035082F00LogDown : Rat := ((1099628321873 : Rat) / 1099511627776)
def q11EdgeS003G035082F00LogUp : Rat := ((549814160937 : Rat) / 549755813888)
def q11EdgeS003G035082F00LogY : Rat := ((116694097 : Rat) / 2199139949649)
theorem q11EdgeS003G035082F00LogK_exact : logRed q11EdgeS003G035082F00LogArgument = q11EdgeS003G035082F00LogK := by
  have hBridge1 : q11EdgeS003G035082F00LogArgument = N3.frac (220099399101182795271657608412888456200172201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8612647275892680123274717704398169029667801 : Int) * 220099399101182795271657608412888456200172201 + (-68908490872717949902048243447425842880050561 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082F00LogArgument.num = (220099399101182795271657608412888456200172201 : Int) ∧ q11EdgeS003G035082F00LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (8612647275892680123274717704398169029667801) (-68908490872717949902048243447425842880050561) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 220099399101182795271657608412888456200172201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (220099399101182795271657608412888456200172201 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 220099399101182795271657608412888456200172201 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (220076041844641065510980507223662640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220099399101182795271657608412888456200172201 : Int) * 1 * (220076041844641065510980507223662640200000000 : Int) = (220099399101182795271657608412888456200172201 : Int) * 27509505230580133188872563402957830025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082F00LogArgument / pow2z (3 : Int)) = N3.frac (220099399101182795271657608412888456200172201) (220076041844641065510980507223662640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (220076041844641065510980507223662640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220076041844641065510980507223662640199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (220099399101182795271657608412888456200172201 : Int) * 3 ≤ (4 : Int) * 220076041844641065510980507223662640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220005970075015876228949203655985192199483397 rfl
  have hBridge42 : (q11EdgeS003G035082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (220076041844641065510980507223662640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220076041844641065510980507223662640199999999 rfl
  have hInt45 : (2 : Int) * 220076041844641065510980507223662640200000000 ≤ (220099399101182795271657608412888456200172201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220146113614266254793011810791340088200516603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G035082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 220099399101182795271657608412888456200172201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G035082F00LogDown_exact : rdn (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK) = q11EdgeS003G035082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogArgument = N3.frac (220099399101182795271657608412888456200172201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220076041844641065510980507223662640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220099399101182795271657608412888456200172201 : Int) * 1 * (220076041844641065510980507223662640200000000 : Int) = (220099399101182795271657608412888456200172201 : Int) * 27509505230580133188872563402957830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK) = N3.frac (220099399101182795271657608412888456200172201) (220076041844641065510980507223662640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (220076041844641065510980507223662640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1099628321873 : Int) * 220076041844641065510980507223662640200000000 ≤ (220099399101182795271657608412888456200172201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186184310203860730619675054760427318414654976 rfl
  have hInt18 : (220099399101182795271657608412888456200172201 : Int) * 1099511627776 < ((1099628321873 : Int)+1) * 220076041844641065510980507223662640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33891731640780334891305452463235321785345023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK)) = N3.frac (1099628321873) 1099511627776 := root129_rdn_cert (1099628321873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F00LogDown = N3.frac (1099628321873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099628321873 : Int) * 1099511627776 = (1099628321873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK)) = q11EdgeS003G035082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F00LogUp_exact : rup (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK) = q11EdgeS003G035082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogArgument = N3.frac (220099399101182795271657608412888456200172201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (220076041844641065510980507223662640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220099399101182795271657608412888456200172201 : Int) * 1 * (220076041844641065510980507223662640200000000 : Int) = (220099399101182795271657608412888456200172201 : Int) * 27509505230580133188872563402957830025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK) = N3.frac (220099399101182795271657608412888456200172201) (220076041844641065510980507223662640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (220076041844641065510980507223662640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1099628321874 : Int)-1) * 220076041844641065510980507223662640200000000 < (220099399101182795271657608412888456200172201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186184310203860730619675054760427318414654975 rfl
  have hInt18 : (220099399101182795271657608412888456200172201 : Int) * 1099511627776 ≤ (1099628321874 : Int) * 220076041844641065510980507223662640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33891731640780334891305452463235321785345024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK)) = N3.frac (1099628321874) 1099511627776 := root129_rup_cert (1099628321874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082F00LogUp = N3.frac (549814160937) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099628321874 : Int) * 549755813888 = (549814160937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082F00LogArgument / pow2z q11EdgeS003G035082F00LogK)) = q11EdgeS003G035082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082F00LogY_exact : logCoordinate q11EdgeS003G035082F00LogDown = q11EdgeS003G035082F00LogY := by
  have hBridge1 : q11EdgeS003G035082F00LogDown = N3.frac (1099628321873) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1099628321873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (116694097 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082F00LogDown - (1 : Rat)) = N3.frac (116694097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1099628321873 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2199139949649 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082F00LogDown + (1 : Rat)) = N3.frac (2199139949649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116694097 : Int) * 1099511627776 * (2199139949649 : Int) = (116694097 : Int) * 1099511627776 * (2199139949649 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082F00LogDown - (1 : Rat)) / (q11EdgeS003G035082F00LogDown + (1 : Rat))) = N3.frac (116694097) (2199139949649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082F00LogDown = ((q11EdgeS003G035082F00LogDown - (1 : Rat)) / (q11EdgeS003G035082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082F00LogDown = N3.frac (116694097) (2199139949649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt23 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116694097 : Int) * 2199139949649 = (116694097 : Int) * 2199139949649 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082F00LogDown = q11EdgeS003G035082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082F00LogH0 : Rat := ((339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284 : Rat) / 339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795)
def q11EdgeS003G035082F00LogH1 : Rat := ((23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121 : Rat) / 70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795)
def q11EdgeS003G035082F00LogH2 : Rat := ((2903265006320353058301339290662553515457111574376634649078275367457935255584 : Rat) / 14516325002405944610140214207200711834578743884434077495182468975241509998795)
def q11EdgeS003G035082F00LogH3 : Rat := ((85759630959104010291476082390499431734780162994685 : Rat) / 600317415399022469994151961144049615996821102950959)
def q11EdgeS003G035082F00LogH4 : Rat := ((1970310437856365899231996 : Rat) / 17732793899854756269151737)
def q11EdgeS003G035082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F00LogP1 : Rat := ((13617512274645409 : Rat) / 4836216518142206255223201)
def q11EdgeS003G035082F00LogP2 : Rat := ((185436640550118381034916684777281 : Rat) / 23388990210351524804966959525092842181694328686401)
def q11EdgeS003G035082F00LogP3 : Rat := ((2525185728860245642636798131707377516452414152929 : Rat) / 113114220797968399559534136679486066243470731567018785676746511495388389601)
def q11EdgeS003G035082F00LogP4 : Rat := ((34386747658513808665339578562554055152029513479958006716573752961 : Rat) / 547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801)
def q11EdgeS003G035082F00LogP5 : Rat := ((468261958324946066518283008190455274881714286005192825733103737329598492638806049 : Rat) / 2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001)
def q11EdgeS003G035082F00LogP6 : Rat := ((6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041 : Rat) / 12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201)
theorem q11EdgeS003G035082F00LogH6_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 6 0 = q11EdgeS003G035082F00LogH6 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082F00LogH5_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 5 1 = q11EdgeS003G035082F00LogH5 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13617512274645409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4836216518142206255223201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH6)) = q11EdgeS003G035082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 5 0 q11EdgeS003G035082F00LogH6 q11EdgeS003G035082F00LogH5 q11EdgeS003G035082F00LogH6_exact hBridge32
theorem q11EdgeS003G035082F00LogH4_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 4 2 = q11EdgeS003G035082F00LogH4 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH4 = N3.frac (1970310437856365899231996) (17732793899854756269151737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53198381699564268807455211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13617512274645409 : Int) * (1 : Int) * (53198381699564268807455211 : Int) = (13617512274645409 : Int) * 4836216518142206255223201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH5) = N3.frac (13617512274645409) (53198381699564268807455211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53198381699564268807455211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17732793899854756269151737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53198381699564268807455211 + (13617512274645409 : Int) * 9) * (17732793899854756269151737 : Int) = (1970310437856365899231996 : Int) * 9 * 53198381699564268807455211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH5)) = N3.frac (1970310437856365899231996) (17732793899854756269151737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17732793899854756269151737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17732793899854756269151737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1970310437856365899231996 : Int) * 17732793899854756269151737 = (1970310437856365899231996 : Int) * 17732793899854756269151737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH5)) = q11EdgeS003G035082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 4 1 q11EdgeS003G035082F00LogH5 q11EdgeS003G035082F00LogH4 q11EdgeS003G035082F00LogH5_exact hBridge32
theorem q11EdgeS003G035082F00LogH3_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 3 3 = q11EdgeS003G035082F00LogH3 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH3 = N3.frac (85759630959104010291476082390499431734780162994685) (600317415399022469994151961144049615996821102950959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F00LogH4 = N3.frac (1970310437856365899231996) (17732793899854756269151737) := rfl
  have hInt19 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17732793899854756269151737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85759630771288924284878851592007087999545871850137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13617512274645409 : Int) * (1970310437856365899231996 : Int) * (85759630771288924284878851592007087999545871850137 : Int) = (26830726572371032971213191962176327306364 : Int) * 4836216518142206255223201 * 17732793899854756269151737 := rfl
  have hBridge23 : ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH4) = N3.frac (26830726572371032971213191962176327306364) (85759630771288924284878851592007087999545871850137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85759630771288924284878851592007087999545871850137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (600317415399022469994151961144049615996821102950959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85759630771288924284878851592007087999545871850137 + (26830726572371032971213191962176327306364 : Int) * 7) * (600317415399022469994151961144049615996821102950959 : Int) = (85759630959104010291476082390499431734780162994685 : Int) * 7 * 85759630771288924284878851592007087999545871850137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH4)) = N3.frac (85759630959104010291476082390499431734780162994685) (600317415399022469994151961144049615996821102950959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (600317415399022469994151961144049615996821102950959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (600317415399022469994151961144049615996821102950959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85759630959104010291476082390499431734780162994685 : Int) * 600317415399022469994151961144049615996821102950959 = (85759630959104010291476082390499431734780162994685 : Int) * 600317415399022469994151961144049615996821102950959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH4)) = q11EdgeS003G035082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 3 2 q11EdgeS003G035082F00LogH4 q11EdgeS003G035082F00LogH3 q11EdgeS003G035082F00LogH4_exact hBridge32
theorem q11EdgeS003G035082F00LogH2_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 2 4 = q11EdgeS003G035082F00LogH2 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH2 = N3.frac (2903265006320353058301339290662553515457111574376634649078275367457935255584) (14516325002405944610140214207200711834578743884434077495182468975241509998795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F00LogH3 = N3.frac (85759630959104010291476082390499431734780162994685) (600317415399022469994151961144049615996821102950959) := rfl
  have hInt19 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (600317415399022469994151961144049615996821102950959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2903265000481188922028042841440142366915748776886815499036493795048301999759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13617512274645409 : Int) * (85759630959104010291476082390499431734780162994685 : Int) * (2903265000481188922028042841440142366915748776886815499036493795048301999759 : Int) = (1167832827254659289844482229708272559497963830008356314481926651165 : Int) * 4836216518142206255223201 * 600317415399022469994151961144049615996821102950959 := rfl
  have hBridge23 : ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH3) = N3.frac (1167832827254659289844482229708272559497963830008356314481926651165) (2903265000481188922028042841440142366915748776886815499036493795048301999759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2903265000481188922028042841440142366915748776886815499036493795048301999759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14516325002405944610140214207200711834578743884434077495182468975241509998795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2903265000481188922028042841440142366915748776886815499036493795048301999759 + (1167832827254659289844482229708272559497963830008356314481926651165 : Int) * 5) * (14516325002405944610140214207200711834578743884434077495182468975241509998795 : Int) = (2903265006320353058301339290662553515457111574376634649078275367457935255584 : Int) * 5 * 2903265000481188922028042841440142366915748776886815499036493795048301999759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH3)) = N3.frac (2903265006320353058301339290662553515457111574376634649078275367457935255584) (14516325002405944610140214207200711834578743884434077495182468975241509998795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14516325002405944610140214207200711834578743884434077495182468975241509998795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14516325002405944610140214207200711834578743884434077495182468975241509998795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2903265006320353058301339290662553515457111574376634649078275367457935255584 : Int) * 14516325002405944610140214207200711834578743884434077495182468975241509998795 = (2903265006320353058301339290662553515457111574376634649078275367457935255584 : Int) * 14516325002405944610140214207200711834578743884434077495182468975241509998795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH3)) = q11EdgeS003G035082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 2 3 q11EdgeS003G035082F00LogH3 q11EdgeS003G035082F00LogH2 q11EdgeS003G035082F00LogH3_exact hBridge32
theorem q11EdgeS003G035082F00LogH1_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 1 5 = q11EdgeS003G035082F00LogH1 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH1 = N3.frac (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121) (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F00LogH2 = N3.frac (2903265006320353058301339290662553515457111574376634649078275367457935255584) (14516325002405944610140214207200711834578743884434077495182468975241509998795) := rfl
  have hInt19 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14516325002405944610140214207200711834578743884434077495182468975241509998795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13617512274645409 : Int) * (2903265006320353058301339290662553515457111574376634649078275367457935255584 : Int) * (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) = (39535246860115888711896138128240985179166293586518945156743946995337254148248105573387213856 : Int) * 4836216518142206255223201 * 14516325002405944610140214207200711834578743884434077495182468975241509998795 := rfl
  have hBridge23 : ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH2) = N3.frac (39535246860115888711896138128240985179166293586518945156743946995337254148248105573387213856) (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 + (39535246860115888711896138128240985179166293586518945156743946995337254148248105573387213856 : Int) * 3) * (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) = (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121 : Int) * 3 * 70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH2)) = N3.frac (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121) (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121 : Int) * 70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 = (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121 : Int) * 70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH2)) = q11EdgeS003G035082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 1 4 q11EdgeS003G035082F00LogH2 q11EdgeS003G035082F00LogH1 q11EdgeS003G035082F00LogH2_exact hBridge32
theorem q11EdgeS003G035082F00LogH0_exact : hsum (q11EdgeS003G035082F00LogY ^ 2) 0 6 = q11EdgeS003G035082F00LogH0 := by
  have hBridge1 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt2 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge6 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge8 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082F00LogH0 = N3.frac (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284) (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082F00LogH1 = N3.frac (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121) (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795) := rfl
  have hInt19 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13617512274645409 : Int) * (23401363625987357287831971336739418543567491165893826058816563507012204889023768885256962818709228121 : Int) * (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) = (318668356420323433932360094807447563945127166081731097442643967854033924580581220817945930480199361890643761366346489 : Int) * 4836216518142206255223201 * 70204090759356331283148247874529841245979517960182597416892855050804773681059544211026571735966042795 := rfl
  have hBridge23 : ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH1) = N3.frac (318668356420323433932360094807447563945127166081731097442643967854033924580581220817945930480199361890643761366346489) (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 + (318668356420323433932360094807447563945127166081731097442643967854033924580581220817945930480199361890643761366346489 : Int) * 1) * (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) = (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284 : Int) * 1 * 339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH1)) = N3.frac (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284) (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284 : Int) * 339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 = (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284 : Int) * 339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082F00LogY ^ 2) * q11EdgeS003G035082F00LogH1)) = q11EdgeS003G035082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 0 5 q11EdgeS003G035082F00LogH1 q11EdgeS003G035082F00LogH0 q11EdgeS003G035082F00LogH1_exact hBridge32
theorem q11EdgeS003G035082F00LogP0_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F00LogP0 := by
  have hBridge1 : q11EdgeS003G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082F00LogP1_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F00LogP1 := by
  have hBridge1 : q11EdgeS003G035082F00LogP1 = N3.frac (13617512274645409) (4836216518142206255223201) := rfl
  have hBridge2 : q11EdgeS003G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt4 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge8 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge10 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13617512274645409 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 1 * 4836216518142206255223201 := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogP0 * (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13617512274645409 : Int) * 4836216518142206255223201 = (13617512274645409 : Int) * 4836216518142206255223201 := rfl
  have hBridge19 : (q11EdgeS003G035082F00LogP0 * (q11EdgeS003G035082F00LogY ^ 2)) = q11EdgeS003G035082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 0 q11EdgeS003G035082F00LogP0 q11EdgeS003G035082F00LogP1 q11EdgeS003G035082F00LogP0_exact hBridge19
theorem q11EdgeS003G035082F00LogP2_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F00LogP2 := by
  have hBridge1 : q11EdgeS003G035082F00LogP2 = N3.frac (185436640550118381034916684777281) (23388990210351524804966959525092842181694328686401) := rfl
  have hBridge2 : q11EdgeS003G035082F00LogP1 = N3.frac (13617512274645409) (4836216518142206255223201) := rfl
  have hBridge3 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt4 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge8 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge10 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge9.trans hBridge8
  have hInt11 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23388990210351524804966959525092842181694328686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13617512274645409 : Int) * (13617512274645409 : Int) * (23388990210351524804966959525092842181694328686401 : Int) = (185436640550118381034916684777281 : Int) * 4836216518142206255223201 * 4836216518142206255223201 := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogP1 * (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (185436640550118381034916684777281) (23388990210351524804966959525092842181694328686401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23388990210351524804966959525092842181694328686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23388990210351524804966959525092842181694328686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185436640550118381034916684777281 : Int) * 23388990210351524804966959525092842181694328686401 = (185436640550118381034916684777281 : Int) * 23388990210351524804966959525092842181694328686401 := rfl
  have hBridge19 : (q11EdgeS003G035082F00LogP1 * (q11EdgeS003G035082F00LogY ^ 2)) = q11EdgeS003G035082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 1 q11EdgeS003G035082F00LogP1 q11EdgeS003G035082F00LogP2 q11EdgeS003G035082F00LogP1_exact hBridge19
theorem q11EdgeS003G035082F00LogP3_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F00LogP3 := by
  have hBridge1 : q11EdgeS003G035082F00LogP3 = N3.frac (2525185728860245642636798131707377516452414152929) (113114220797968399559534136679486066243470731567018785676746511495388389601) := rfl
  have hBridge2 : q11EdgeS003G035082F00LogP2 = N3.frac (185436640550118381034916684777281) (23388990210351524804966959525092842181694328686401) := rfl
  have hBridge3 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt4 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge8 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge10 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge9.trans hBridge8
  have hInt11 : (23388990210351524804966959525092842181694328686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (113114220797968399559534136679486066243470731567018785676746511495388389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185436640550118381034916684777281 : Int) * (13617512274645409 : Int) * (113114220797968399559534136679486066243470731567018785676746511495388389601 : Int) = (2525185728860245642636798131707377516452414152929 : Int) * 23388990210351524804966959525092842181694328686401 * 4836216518142206255223201 := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogP2 * (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (2525185728860245642636798131707377516452414152929) (113114220797968399559534136679486066243470731567018785676746511495388389601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113114220797968399559534136679486066243470731567018785676746511495388389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (113114220797968399559534136679486066243470731567018785676746511495388389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2525185728860245642636798131707377516452414152929 : Int) * 113114220797968399559534136679486066243470731567018785676746511495388389601 = (2525185728860245642636798131707377516452414152929 : Int) * 113114220797968399559534136679486066243470731567018785676746511495388389601 := rfl
  have hBridge19 : (q11EdgeS003G035082F00LogP2 * (q11EdgeS003G035082F00LogY ^ 2)) = q11EdgeS003G035082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 2 q11EdgeS003G035082F00LogP2 q11EdgeS003G035082F00LogP3 q11EdgeS003G035082F00LogP2_exact hBridge19
theorem q11EdgeS003G035082F00LogP4_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F00LogP4 := by
  have hBridge1 : q11EdgeS003G035082F00LogP4 = N3.frac (34386747658513808665339578562554055152029513479958006716573752961) (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801) := rfl
  have hBridge2 : q11EdgeS003G035082F00LogP3 = N3.frac (2525185728860245642636798131707377516452414152929) (113114220797968399559534136679486066243470731567018785676746511495388389601) := rfl
  have hBridge3 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt4 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge8 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge10 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge9.trans hBridge8
  have hInt11 : (113114220797968399559534136679486066243470731567018785676746511495388389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2525185728860245642636798131707377516452414152929 : Int) * (13617512274645409 : Int) * (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 : Int) = (34386747658513808665339578562554055152029513479958006716573752961 : Int) * 113114220797968399559534136679486066243470731567018785676746511495388389601 * 4836216518142206255223201 := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogP3 * (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (34386747658513808665339578562554055152029513479958006716573752961) (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34386747658513808665339578562554055152029513479958006716573752961 : Int) * 547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 = (34386747658513808665339578562554055152029513479958006716573752961 : Int) * 547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 := rfl
  have hBridge19 : (q11EdgeS003G035082F00LogP3 * (q11EdgeS003G035082F00LogY ^ 2)) = q11EdgeS003G035082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 3 q11EdgeS003G035082F00LogP3 q11EdgeS003G035082F00LogP4 q11EdgeS003G035082F00LogP3_exact hBridge19
theorem q11EdgeS003G035082F00LogP5_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F00LogP5 := by
  have hBridge1 : q11EdgeS003G035082F00LogP5 = N3.frac (468261958324946066518283008190455274881714286005192825733103737329598492638806049) (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001) := rfl
  have hBridge2 : q11EdgeS003G035082F00LogP4 = N3.frac (34386747658513808665339578562554055152029513479958006716573752961) (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801) := rfl
  have hBridge3 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt4 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge8 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge10 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge9.trans hBridge8
  have hInt11 : (547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34386747658513808665339578562554055152029513479958006716573752961 : Int) * (13617512274645409 : Int) * (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 : Int) = (468261958324946066518283008190455274881714286005192825733103737329598492638806049 : Int) * 547044863059919464544012321100232529189450789300124135716048221175102132579684760085921338202332801 * 4836216518142206255223201 := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogP4 * (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (468261958324946066518283008190455274881714286005192825733103737329598492638806049) (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (468261958324946066518283008190455274881714286005192825733103737329598492638806049 : Int) * 2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 = (468261958324946066518283008190455274881714286005192825733103737329598492638806049 : Int) * 2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 := rfl
  have hBridge19 : (q11EdgeS003G035082F00LogP4 * (q11EdgeS003G035082F00LogY ^ 2)) = q11EdgeS003G035082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 4 q11EdgeS003G035082F00LogP4 q11EdgeS003G035082F00LogP5 q11EdgeS003G035082F00LogP4_exact hBridge19
theorem q11EdgeS003G035082F00LogP6_exact : (q11EdgeS003G035082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F00LogP6 := by
  have hBridge1 : q11EdgeS003G035082F00LogP6 = N3.frac (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041) (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201) := rfl
  have hBridge2 : q11EdgeS003G035082F00LogP5 = N3.frac (468261958324946066518283008190455274881714286005192825733103737329598492638806049) (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001) := rfl
  have hBridge3 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hInt4 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge8 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge10 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge9.trans hBridge8
  have hInt11 : (2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (468261958324946066518283008190455274881714286005192825733103737329598492638806049 : Int) * (13617512274645409 : Int) * (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 : Int) = (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041 : Int) * 2645627402895223739592307673434710850570148700248500987601205494929414272067578040491574304969096888195686826501969138516001 * 4836216518142206255223201 := rfl
  have hBridge15 : (q11EdgeS003G035082F00LogP5 * (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041) (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041 : Int) * 12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 = (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041 : Int) * 12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 := rfl
  have hBridge19 : (q11EdgeS003G035082F00LogP5 * (q11EdgeS003G035082F00LogY ^ 2)) = q11EdgeS003G035082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00LogY ^ 2) 5 q11EdgeS003G035082F00LogP5 q11EdgeS003G035082F00LogP6 q11EdgeS003G035082F00LogP5_exact hBridge19
def q11EdgeS003G035082F00LogPositive : QI := ⟨((1143243421131 : Rat) / 549755813888), ((285810855283 : Rat) / 137438953472)⟩
theorem q11EdgeS003G035082F00LogPositive_exact : logPos q11EdgeS003G035082F00LogArgument q11EdgeS003G035082F00LogK = q11EdgeS003G035082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082F00LogArgument q11EdgeS003G035082F00LogK q11EdgeS003G035082F00LogDown q11EdgeS003G035082F00LogUp q11EdgeS003G035082F00LogY q11EdgeS003G035082F00LogH0 q11EdgeS003G035082F00LogP6 q11EdgeS003G035082F00LogPositive
    q11EdgeS003G035082F00LogDown_exact q11EdgeS003G035082F00LogUp_exact q11EdgeS003G035082F00LogY_exact q11EdgeS003G035082F00LogH0_exact q11EdgeS003G035082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F00LogDown = N3.frac (1099628321873) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F00LogUp = N3.frac (549814160937) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082F00LogY = N3.frac (116694097) (2199139949649) := rfl
  have hBridge7 : q11EdgeS003G035082F00LogH0 = N3.frac (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284) (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795) := rfl
  have hBridge8 : q11EdgeS003G035082F00LogP6 = N3.frac (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041) (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1099628321873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099628321872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2199139949649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2199139949648 rfl
  have hInt15 : (0 : Int) * 2199139949649 ≤ (116694097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116694097 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116694097 : Int) * (339522183690222069668002918689814653963949980477018126157219135958585466102706439776999923288980031131979171291729800809233284 : Int) * (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) = (39620234637198592149378690389872344141690613524933259484548767101807360364179437245861887417276794783978197216696732673423347338724548 : Int) * 2199139949649 * 339522183371553713247679484757454559156502416531890960075488038515941498248672515196418702471034100651779809401086039442886795 := rfl
  have hBridge21 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0) = N3.frac (39620234637198592149378690389872344141690613524933259484548767101807360364179437245861887417276794783978197216696732673423347338724548) (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (39620234637198592149378690389872344141690613524933259484548767101807360364179437245861887417276794783978197216696732673423347338724548 : Int) * (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) = (79240469274397184298757380779744688283381227049866518969097534203614720728358874491723774834553589567956394433393465346846694677449096 : Int) * 1 * 746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) = N3.frac (79240469274397184298757380779744688283381227049866518969097534203614720728358874491723774834553589567956394433393465346846694677449096) (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28137615087402882319326913429965466162776810560609459340780947187876705422775971840312757071333117028380960427173054987329818747513109523364175339297510286290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116694097 : Int) * (6376562965239450023461284425284665753382981736342992067773608687664656207006998854498464599279041 : Int) * (28137615087402882319326913429965466162776810560609459340780947187876705422775971840312757071333117028380960427173054987329818747513109523364175339297510286290449 : Int) = (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * 2199139949649 * 12794826946731546838403661563351232545028838743943777538989827866144733082491077092327446068514216477414022882329693032509159320180520773472164939201 := rfl
  have hBridge31 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) = N3.frac (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977) (28137615087402882319326913429965466162776810560609459340780947187876705422775971840312757071333117028380960427173054987329818747513109523364175339297510286290449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199139949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (116694097 : Int) * (116694097 : Int) * (4836216518142206255223201 : Int) = (13617512274645409 : Int) * 2199139949649 * 2199139949649 := rfl
  have hBridge36 : (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) = N3.frac (13617512274645409) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082F00LogY ^ 2) = (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogY) := pow_two q11EdgeS003G035082F00LogY
  have hBridge38 : (q11EdgeS003G035082F00LogY ^ 2) = N3.frac (13617512274645409) (4836216518142206255223201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4836216518142206255223201 - (13617512274645409 : Int) * 1) * (4836216518142206255223201 : Int) = (4836216504524693980577792 : Int) * 1 * 4836216518142206255223201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2)) = N3.frac (4836216504524693980577792) (4836216518142206255223201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28137615087402882319326913429965466162776810560609459340780947187876705422775971840312757071333117028380960427173054987329818747513109523364175339297510286290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4836216518142206255223201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (28137615008174767243299238105565793073408854776227670721282829574464542486832451367660310136253919129056658248507698838884468697184752395358886322526464935723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4836216504524693980577792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * 4836216518142206255223201 * (28137615008174767243299238105565793073408854776227670721282829574464542486832451367660310136253919129056658248507698838884468697184752395358886322526464935723008 : Int) = (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * 28137615087402882319326913429965466162776810560609459340780947187876705422775971840312757071333117028380960427173054987329818747513109523364175339297510286290449 * (4836216504524693980577792 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))) = N3.frac (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977) (28137615008174767243299238105565793073408854776227670721282829574464542486832451367660310136253919129056658248507698838884468697184752395358886322526464935723008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28137615008174767243299238105565793073408854776227670721282829574464542486832451367660310136253919129056658248507698838884468697184752395358886322526464935723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * (14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 : Int) = (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * 1 * 28137615008174767243299238105565793073408854776227670721282829574464542486832451367660310136253919129056658248507698838884468697184752395358886322526464935723008 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2)))) = N3.frac (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977) (14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G035082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G035082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G035082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G035082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((549814160937 : Int) * 1099511627776 - (1099628321873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G035082F00LogUp - q11EdgeS003G035082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099628321873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1099628321873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1099628321873 : Int) = (1 : Int) * 1099511627776 * (1099628321873 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082F00LogUp - q11EdgeS003G035082F00LogDown) / q11EdgeS003G035082F00LogDown) = N3.frac (1) (1099628321873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((79240469274397184298757380779744688283381227049866518969097534203614720728358874491723774834553589567956394433393465346846694677449096 : Int) * 14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 - (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * 746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955) * (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) = (574836097996682346904823687358472001202706631425638608787838114701092083391561265037953162489843019280367631684457170005185155203505394550286812514274021537903 : Int) * 746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 * 14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) = N3.frac (574836097996682346904823687358472001202706631425638608787838114701092083391561265037953162489843019280367631684457170005185155203505394550286812514274021537903) (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((574836097996682346904823687358472001202706631425638608787838114701092083391561265037953162489843019280367631684457170005185155203505394550286812514274021537903 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040) * (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 : Int) = (1074204540345008604104513953045231951868420301286695994535838335116392559499013632070535414610503106836731365972563198098300139439737849646541525065411684531014892617224700188479 : Int) * 5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogK : Rat) * L2.lo)) = N3.frac (1074204540345008604104513953045231951868420301286695994535838335116392559499013632070535414610503106836731365972563198098300139439737849646541525065411684531014892617224700188479) (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((79240469274397184298757380779744688283381227049866518969097534203614720728358874491723774834553589567956394433393465346846694677449096 : Int) * 14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 + (744107257192260009264443400468758038037851748890037541627004066238382094892126804005732714299334540520977 : Int) * 746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955) * (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) = (574836097996682346904823687358472001202706631425639181750426152741299217012979625981642451635689664609274684477588173559398222141144478964476823001870222690193 : Int) * 746656797244437178010400846375598882200836216202889511143167034261049359142415296750142412697271843988317048128539169626346894367506984955 * 14068807504087383621649619052782896536704427388113835360641414787232271243416225683830155068126959564528329124253849419442234348592376197679443161263232467861504 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) = N3.frac (574836097996682346904823687358472001202706631425639181750426152741299217012979625981642451635689664609274684477588173559398222141144478964476823001870222690193) (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099628321873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((574836097996682346904823687358472001202706631425639181750426152741299217012979625981642451635689664609274684477588173559398222141144478964476823001870222690193 : Int) * 1099628321873 + (1 : Int) * 5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040) * (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) = (574836102922429330074299165089598247142803652558564190304096426371502075534352079088994473639396666276834699865393758646886843402184788099236408947402175350673 : Int) * 5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 * 1099628321873 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogUp - q11EdgeS003G035082F00LogDown) / q11EdgeS003G035082F00LogDown)) = N3.frac (574836102922429330074299165089598247142803652558564190304096426371502075534352079088994473639396666276834699865393758646886843402184788099236408947402175350673) (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((574836102922429330074299165089598247142803652558564190304096426371502075534352079088994473639396666276834699865393758646886843402184788099236408947402175350673 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040) * (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 : Int) = (1074204540345478359944760053294041008563304163498600250505974011685848840191465454818081068392136035142530878470643220422449454494317763307831191266913275513655400014996443343041 : Int) * 5416490889073642694335103335321415166631204544423826613846944693084424428715246888274609701228879432343406712837732026485260224208064836106585617086344500126679040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogUp - q11EdgeS003G035082F00LogDown) / q11EdgeS003G035082F00LogDown)) + ((q11EdgeS003G035082F00LogK : Rat) * L2.hi)) = N3.frac (1074204540345478359944760053294041008563304163498600250505974011685848840191465454818081068392136035142530878470643220422449454494317763307831191266913275513655400014996443343041) (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2286486842262 : Int) * 516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 ≤ (1074204540345008604104513953045231951868420301286695994535838335116392559499013632070535414610503106836731365972563198098300139439737849646541525065411684531014892617224700188479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176577946244867272231114401559831585133676047253825179974466269855402421634137130215331812102821884484680563868076598577346478737850914177208083639512901614574999788119291592704 rfl
  have hInt114 : (1074204540345008604104513953045231951868420301286695994535838335116392559499013632070535414610503106836731365972563198098300139439737849646541525065411684531014892617224700188479 : Int) * 1099511627776 < ((2286486842262 : Int)+1) * 516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339978878350931477152345007707728912782660445706515950649059797218841546253287995695866775431975729836399330468407550066648827678476069857004564474342889489425000211880708407295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogK : Rat) * L2.lo))) = N3.frac (2286486842262) 1099511627776 := root129_rdn_cert (2286486842262 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2286486842264 : Int)-1) * 516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 < (1074204540345478359944760053294041008563304163498600250505974011685848840191465454818081068392136035142530878470643220422449454494317763307831191266913275513655400014996443343041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176523130215340819851779524295096999101883880679527837804878910205622519358858502621484277399152158034822089863424560069974325919664734803700552302484758069154230957569071906815 rfl
  have hInt118 : (1074204540345478359944760053294041008563304163498600250505974011685848840191465454818081068392136035142530878470643220422449454494317763307831191266913275513655400014996443343041 : Int) * 1099511627776 ≤ (2286486842264 : Int) * 516556824595798749383459409267560497916336492960341130623526067074243967887425125911198587534797614321079894336484148643995306416326984034212648113855791104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340033694380457929531679884972463498814452612280813292818647156868621448528566623289714310135645456286257804473059588574020980496662249230512095811371033034845769042430928093184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogUp - q11EdgeS003G035082F00LogDown) / q11EdgeS003G035082F00LogDown)) + ((q11EdgeS003G035082F00LogK : Rat) * L2.hi))) = N3.frac (2286486842264) 1099511627776 := root129_rup_cert (2286486842264 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082F00LogPositive.lo = N3.frac (1143243421131) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G035082F00LogPositive.hi = N3.frac (285810855283) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2286486842262 : Int) * 549755813888 = (1143243421131 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogK : Rat) * L2.lo))) = q11EdgeS003G035082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2286486842264 : Int) * 137438953472 = (285810855283 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082F00LogY * q11EdgeS003G035082F00LogP6) / ((1 : Rat) - (q11EdgeS003G035082F00LogY ^ 2))))) + ((q11EdgeS003G035082F00LogUp - q11EdgeS003G035082F00LogDown) / q11EdgeS003G035082F00LogDown)) + ((q11EdgeS003G035082F00LogK : Rat) * L2.hi))) = q11EdgeS003G035082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082F00LogValue : QI := ⟨((1143243421131 : Rat) / 549755813888), ((285810855283 : Rat) / 137438953472)⟩
theorem q11EdgeS003G035082F00LogValue_exact : logI q11EdgeS003G035082F00LogArgument = q11EdgeS003G035082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082F00LogArgument q11EdgeS003G035082F00LogK q11EdgeS003G035082F00LogPositive q11EdgeS003G035082F00LogValue q11EdgeS003G035082F00LogK_exact q11EdgeS003G035082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F00LogArgument = N3.frac (220099399101182795271657608412888456200172201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (220099399101182795271657608412888456200172201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220099399101182795271657608412888456200172200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F00LogPositive.lo = N3.frac (1143243421131) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082F00LogPositive.hi = N3.frac (285810855283) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G035082F00LogValue.lo = N3.frac (1143243421131) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082F00LogValue.hi = N3.frac (285810855283) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1143243421131 : Int) * 549755813888 = (1143243421131 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082F00LogPositive.lo = q11EdgeS003G035082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (285810855283 : Int) * 137438953472 = (285810855283 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G035082F00LogPositive.hi = q11EdgeS003G035082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082F00AtanMagnitude : Rat := ((4872561222554754558383 : Rat) / 844769744650000000000)
def q11EdgeS003G035082F00AtanReduced : Rat := ((844769744650000000000 : Rat) / 4872561222554754558383)
def q11EdgeS003G035082F00AtanRatio : Rat := ((-1493482243954754558383 : Rat) / 20335014634869018233532)
def q11EdgeS003G035082F00AtanDown : Rat := ((-80752392983 : Rat) / 1099511627776)
def q11EdgeS003G035082F00AtanUp : Rat := ((-40376196491 : Rat) / 549755813888)
def q11EdgeS003G035082F00AtanIndex : Nat := 1
theorem q11EdgeS003G035082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082F00AtanArgument = q11EdgeS003G035082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082F00AtanArgument = N3.frac (4872561222554754558383) (844769744650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (0 : Int) * 844769744650000000000 ≤ (4872561222554754558383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4872561222554754558383 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082F00AtanMagnitude = N3.frac (4872561222554754558383) (844769744650000000000) := rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4872561222554754558383 : Int) * 844769744650000000000 = (4872561222554754558383 : Int) * 844769744650000000000 := rfl
  have hBridge11 : q11EdgeS003G035082F00AtanArgument = q11EdgeS003G035082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082F00AtanMagnitude = q11EdgeS003G035082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G035082F00AtanMagnitude = N3.frac (4872561222554754558383) (844769744650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (1 : Int) * 844769744650000000000 < (4872561222554754558383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4027791477904754558382 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 844769744650000000000 * (4872561222554754558383 : Int) = (844769744650000000000 : Int) * 1 * (4872561222554754558383 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082F00AtanMagnitude) = N3.frac (844769744650000000000) (4872561222554754558383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082F00AtanReduced = N3.frac (844769744650000000000) (4872561222554754558383) := rfl
  have hInt14 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (844769744650000000000 : Int) * 4872561222554754558383 = (844769744650000000000 : Int) * 4872561222554754558383 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082F00AtanMagnitude) = q11EdgeS003G035082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082F00AtanIndex_exact : atIdx q11EdgeS003G035082F00AtanReduced = q11EdgeS003G035082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G035082F00AtanReduced = N3.frac (844769744650000000000) (4872561222554754558383) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4872561222554754558383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4872561222554754558382 rfl
  have hInt12 : (1 : Int) * 4872561222554754558383 ≤ (844769744650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1885596734645245441617 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4872561222554754558383 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4872561222554754558382 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (844769744650000000000 : Int) * 8 < (3 : Int) * 4872561222554754558383 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7859525710464263675148 rfl
  have hBridge25 : q11EdgeS003G035082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082F00AtanIndex]
theorem q11EdgeS003G035082F00AtanRatio_exact : (q11EdgeS003G035082F00AtanReduced - (q11EdgeS003G035082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082F00AtanReduced * ((q11EdgeS003G035082F00AtanIndex : Rat) / 4)) = q11EdgeS003G035082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G035082F00AtanReduced = N3.frac (844769744650000000000) (4872561222554754558383) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19490244890219018233532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((844769744650000000000 : Int) * 4 - (1 : Int) * 4872561222554754558383) * (19490244890219018233532 : Int) = (-1493482243954754558383 : Int) * 4872561222554754558383 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082F00AtanReduced - ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1493482243954754558383) (19490244890219018233532) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (844769744650000000000 : Int) * (1 : Int) * (4872561222554754558383 : Int) = (211192436162500000000 : Int) * 4872561222554754558383 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082F00AtanReduced * ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (211192436162500000000) (4872561222554754558383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4872561222554754558383 + (211192436162500000000 : Int) * 1) * (4872561222554754558383 : Int) = (5083753658717254558383 : Int) * 1 * 4872561222554754558383 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082F00AtanReduced * ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5083753658717254558383) (4872561222554754558383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19490244890219018233532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4872561222554754558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20335014634869018233532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5083753658717254558383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1493482243954754558383 : Int) * 4872561222554754558383 * (20335014634869018233532 : Int) = (-1493482243954754558383 : Int) * 19490244890219018233532 * (5083753658717254558383 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082F00AtanReduced - ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F00AtanReduced * ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1493482243954754558383) (20335014634869018233532) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082F00AtanRatio = N3.frac (-1493482243954754558383) (20335014634869018233532) := rfl
  have hInt35 : (20335014634869018233532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20335014634869018233532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1493482243954754558383 : Int) * 20335014634869018233532 = (-1493482243954754558383 : Int) * 20335014634869018233532 := rfl
  have hBridge38 : ((q11EdgeS003G035082F00AtanReduced - ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082F00AtanReduced * ((q11EdgeS003G035082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082F00AtanDown_exact : rdn q11EdgeS003G035082F00AtanRatio = q11EdgeS003G035082F00AtanDown := by
  have hBridge1 : q11EdgeS003G035082F00AtanRatio = N3.frac (-1493482243954754558383) (20335014634869018233532) := rfl
  have hInt2 : 0 < (20335014634869018233532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-80752392983 : Int) * 20335014634869018233532 ≤ (-1493482243954754558383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4753894943320175659748 rfl
  have hInt4 : (-1493482243954754558383 : Int) * 1099511627776 < ((-80752392983 : Int)+1) * 20335014634869018233532 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15581119691548842573783 rfl
  have hBridge5 : (rdn q11EdgeS003G035082F00AtanRatio) = N3.frac (-80752392983) 1099511627776 := root129_rdn_cert (-80752392983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80752392983 : Int) * 1099511627776 = (-80752392983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082F00AtanRatio) = q11EdgeS003G035082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082F00AtanUp_exact : rup q11EdgeS003G035082F00AtanRatio = q11EdgeS003G035082F00AtanUp := by
  have hBridge1 : q11EdgeS003G035082F00AtanRatio = N3.frac (-1493482243954754558383) (20335014634869018233532) := rfl
  have hInt2 : 0 < (20335014634869018233532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-80752392982 : Int)-1) * 20335014634869018233532 < (-1493482243954754558383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4753894943320175659747 rfl
  have hInt4 : (-1493482243954754558383 : Int) * 1099511627776 ≤ (-80752392982 : Int) * 20335014634869018233532 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15581119691548842573784 rfl
  have hBridge5 : (rup q11EdgeS003G035082F00AtanRatio) = N3.frac (-80752392982) 1099511627776 := root129_rup_cert (-80752392982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082F00AtanUp = N3.frac (-40376196491) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80752392982 : Int) * 549755813888 = (-40376196491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082F00AtanRatio) = q11EdgeS003G035082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082F00AtanH0 : Rat := ((8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G035082F00AtanH1 : Rat := ((2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G035082F00AtanH2 : Rat := ((1219727183282589856549210639028313642914771944959799337964234607164356101813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G035082F00AtanH3 : Rat := ((144084323574861932229055610874904507035087346437919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G035082F00AtanH4 : Rat := ((13239495475008593113023335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082F00AtanP1 : Rat := ((6520948972480867638289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082F00AtanP2 : Rat := ((42522775501699283447368678463369640538847521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082F00AtanP3 : Rat := ((277288849214840553278250881468328563771958844772436892781152331569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082F00AtanP4 : Rat := ((1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082F00AtanP5 : Rat := ((11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082F00AtanP6 : Rat := ((76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082F00AtanH6_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 6 0 = q11EdgeS003G035082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082F00AtanH5_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 5 1 = q11EdgeS003G035082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6520948972480867638289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH6)) = q11EdgeS003G035082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F00AtanDown ^ 2) 5 0 q11EdgeS003G035082F00AtanH6 q11EdgeS003G035082F00AtanH5 q11EdgeS003G035082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5130a2bb4e0e9b12 : q11EdgeS003G035082F00AtanH4 = N3.frac (13239495475008593113023335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanH4_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 4 2 = q11EdgeS003G035082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH4 = N3.frac (13239495475008593113023335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5130a2bb4e0e9b12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6520948972480867638289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6520948972480867638289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH5) = N3.frac (-6520948972480867638289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6520948972480867638289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239495475008593113023335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH5)) = N3.frac (13239495475008593113023335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239495475008593113023335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239495475008593113023335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH5)) = q11EdgeS003G035082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F00AtanDown ^ 2) 4 1 q11EdgeS003G035082F00AtanH5 q11EdgeS003G035082F00AtanH4 q11EdgeS003G035082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a020ab6dcd7e752c : q11EdgeS003G035082F00AtanH3 = N3.frac (144084323574861932229055610874904507035087346437919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanH3_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 3 3 = q11EdgeS003G035082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH3 = N3.frac (144084323574861932229055610874904507035087346437919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a020ab6dcd7e752c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F00AtanH4 = N3.frac (13239495475008593113023335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5130a2bb4e0e9b12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6520948972480867638289 : Int) * (13239495475008593113023335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-86334074413922381872741080572501701549996473815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH4) = N3.frac (-86334074413922381872741080572501701549996473815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-86334074413922381872741080572501701549996473815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144084323574861932229055610874904507035087346437919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH4)) = N3.frac (144084323574861932229055610874904507035087346437919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144084323574861932229055610874904507035087346437919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144084323574861932229055610874904507035087346437919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH4)) = q11EdgeS003G035082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F00AtanDown ^ 2) 3 2 q11EdgeS003G035082F00AtanH4 q11EdgeS003G035082F00AtanH3 q11EdgeS003G035082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc1055934db165b9 : q11EdgeS003G035082F00AtanH2 = N3.frac (1219727183282589856549210639028313642914771944959799337964234607164356101813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanH2_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 2 4 = q11EdgeS003G035082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH2 = N3.frac (1219727183282589856549210639028313642914771944959799337964234607164356101813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc1055934db165b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F00AtanH3 = N3.frac (144084323574861932229055610874904507035087346437919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a020ab6dcd7e752c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6520948972480867638289 : Int) * (144084323574861932229055610874904507035087346437919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-939566521766096770402905797305777710734879115000920002807698066285880591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH3) = N3.frac (-939566521766096770402905797305777710734879115000920002807698066285880591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-939566521766096770402905797305777710734879115000920002807698066285880591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219727183282589856549210639028313642914771944959799337964234607164356101813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH3)) = N3.frac (1219727183282589856549210639028313642914771944959799337964234607164356101813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219727183282589856549210639028313642914771944959799337964234607164356101813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219727183282589856549210639028313642914771944959799337964234607164356101813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH3)) = q11EdgeS003G035082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F00AtanDown ^ 2) 2 3 q11EdgeS003G035082F00AtanH3 q11EdgeS003G035082F00AtanH2 q11EdgeS003G035082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9851d16737e8c969 : q11EdgeS003G035082F00AtanH1 = N3.frac (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanH1_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 1 5 = q11EdgeS003G035082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH1 = N3.frac (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9851d16737e8c969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F00AtanH2 = N3.frac (1219727183282589856549210639028313642914771944959799337964234607164356101813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc1055934db165b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6520948972480867638289 : Int) * (1219727183282589856549210639028313642914771944959799337964234607164356101813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7953778722533587240544195810793391147955394869370828537508010039049438989856055284176203741117957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH2) = N3.frac (-7953778722533587240544195810793391147955394869370828537508010039049438989856055284176203741117957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7953778722533587240544195810793391147955394869370828537508010039049438989856055284176203741117957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH2)) = N3.frac (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH2)) = q11EdgeS003G035082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F00AtanDown ^ 2) 1 4 q11EdgeS003G035082F00AtanH2 q11EdgeS003G035082F00AtanH1 q11EdgeS003G035082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06af7560409271e6 : q11EdgeS003G035082F00AtanH0 = N3.frac (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanH0_exact : hsum (-q11EdgeS003G035082F00AtanDown ^ 2) 0 6 = q11EdgeS003G035082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge8 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (-6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082F00AtanH0 = N3.frac (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06af7560409271e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082F00AtanH1 = N3.frac (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9851d16737e8c969
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6520948972480867638289 : Int) * (2459111247766117557925705874815039301218168328452563120751325046995614344286783779992345006670627323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16035738964336608603789991053863961559163773742621197317869907802688292249501509768005193395518671498368548467717084370347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH1) = N3.frac (-16035738964336608603789991053863961559163773742621197317869907802688292249501509768005193395518671498368548467717084370347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16035738964336608603789991053863961559163773742621197317869907802688292249501509768005193395518671498368548467717084370347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH1)) = N3.frac (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082F00AtanDown ^ 2)) * q11EdgeS003G035082F00AtanH1)) = q11EdgeS003G035082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082F00AtanDown ^ 2) 0 5 q11EdgeS003G035082F00AtanH1 q11EdgeS003G035082F00AtanH0 q11EdgeS003G035082F00AtanH1_exact hBridge33
theorem q11EdgeS003G035082F00AtanP0_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_500032f37be57638 : q11EdgeS003G035082F00AtanP1 = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanP1_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP1 = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_500032f37be57638
  have hBridge2 : q11EdgeS003G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge10 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6520948972480867638289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00AtanP0 * (q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6520948972480867638289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6520948972480867638289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F00AtanP0 * (q11EdgeS003G035082F00AtanDown ^ 2)) = q11EdgeS003G035082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00AtanDown ^ 2) 0 q11EdgeS003G035082F00AtanP0 q11EdgeS003G035082F00AtanP1 q11EdgeS003G035082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8822ecc4506a0f0 : q11EdgeS003G035082F00AtanP2 = N3.frac (42522775501699283447368678463369640538847521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanP2_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP2 = N3.frac (42522775501699283447368678463369640538847521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8822ecc4506a0f0
  have hBridge2 : q11EdgeS003G035082F00AtanP1 = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_500032f37be57638
  have hBridge3 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge10 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6520948972480867638289 : Int) * (6520948972480867638289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42522775501699283447368678463369640538847521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00AtanP1 * (q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (42522775501699283447368678463369640538847521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42522775501699283447368678463369640538847521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42522775501699283447368678463369640538847521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F00AtanP1 * (q11EdgeS003G035082F00AtanDown ^ 2)) = q11EdgeS003G035082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00AtanDown ^ 2) 1 q11EdgeS003G035082F00AtanP1 q11EdgeS003G035082F00AtanP2 q11EdgeS003G035082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f369e8d57392f501 : q11EdgeS003G035082F00AtanP3 = N3.frac (277288849214840553278250881468328563771958844772436892781152331569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanP3_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP3 = N3.frac (277288849214840553278250881468328563771958844772436892781152331569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f369e8d57392f501
  have hBridge2 : q11EdgeS003G035082F00AtanP2 = N3.frac (42522775501699283447368678463369640538847521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8822ecc4506a0f0
  have hBridge3 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge10 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42522775501699283447368678463369640538847521 : Int) * (6520948972480867638289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (277288849214840553278250881468328563771958844772436892781152331569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00AtanP2 * (q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (277288849214840553278250881468328563771958844772436892781152331569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277288849214840553278250881468328563771958844772436892781152331569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (277288849214840553278250881468328563771958844772436892781152331569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F00AtanP2 * (q11EdgeS003G035082F00AtanDown ^ 2)) = q11EdgeS003G035082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00AtanDown ^ 2) 2 q11EdgeS003G035082F00AtanP2 q11EdgeS003G035082F00AtanP3 q11EdgeS003G035082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7efae004dcc28970 : q11EdgeS003G035082F00AtanP4 = N3.frac (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanP4_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP4 = N3.frac (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7efae004dcc28970
  have hBridge2 : q11EdgeS003G035082F00AtanP3 = N3.frac (277288849214840553278250881468328563771958844772436892781152331569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f369e8d57392f501
  have hBridge3 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge10 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277288849214840553278250881468328563771958844772436892781152331569 : Int) * (6520948972480867638289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00AtanP3 * (q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F00AtanP3 * (q11EdgeS003G035082F00AtanDown ^ 2)) = q11EdgeS003G035082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00AtanDown ^ 2) 3 q11EdgeS003G035082F00AtanP3 q11EdgeS003G035082F00AtanP4 q11EdgeS003G035082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8903cc0ce900575e : q11EdgeS003G035082F00AtanP5 = N3.frac (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanP5_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP5 = N3.frac (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8903cc0ce900575e
  have hBridge2 : q11EdgeS003G035082F00AtanP4 = N3.frac (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7efae004dcc28970
  have hBridge3 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge10 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1808186436367916747089536324293605576527499104258431105165155999795239931681530887845441 : Int) * (6520948972480867638289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00AtanP4 * (q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F00AtanP4 * (q11EdgeS003G035082F00AtanDown ^ 2)) = q11EdgeS003G035082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00AtanDown ^ 2) 4 q11EdgeS003G035082F00AtanP4 q11EdgeS003G035082F00AtanP5 q11EdgeS003G035082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6290d4027aa78760 : q11EdgeS003G035082F00AtanP6 = N3.frac (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanP6_exact : (q11EdgeS003G035082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G035082F00AtanP6 = N3.frac (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6290d4027aa78760
  have hBridge2 : q11EdgeS003G035082F00AtanP5 = N3.frac (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8903cc0ce900575e
  have hBridge3 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80752392983 : Int) * (-80752392983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6520948972480867638289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082F00AtanDown ^ 2) = (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanDown) := pow_two q11EdgeS003G035082F00AtanDown
  have hBridge10 : (q11EdgeS003G035082F00AtanDown ^ 2) = N3.frac (6520948972480867638289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11791091484287208466957539191122962557117606743454195885487862655341586797907824668013779250354894549325690449 : Int) * (6520948972480867638289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082F00AtanP5 * (q11EdgeS003G035082F00AtanDown ^ 2)) = N3.frac (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082F00AtanP5 * (q11EdgeS003G035082F00AtanDown ^ 2)) = q11EdgeS003G035082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082F00AtanDown ^ 2) 5 q11EdgeS003G035082F00AtanP5 q11EdgeS003G035082F00AtanP6 q11EdgeS003G035082F00AtanP5_exact hBridge19
def q11EdgeS003G035082F00AtanSeries : QI := ⟨((-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567 : Rat) / (45045 * 2 ^ 520)), ((-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G035082F00AtanShifted : QI := ⟨((2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G035082F00AtanPositive : QI := ⟨((20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G035082F00AtanValue : QI := ⟨((1538359605723 : Rat) / 1099511627776), ((1538359605725 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_58b9da163e1969f9 : q11EdgeS003G035082F00AtanSeries.lo = N3.frac (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c878ac62f292771e : q11EdgeS003G035082F00AtanSeries.hi = N3.frac (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanSeries_exact : atser q11EdgeS003G035082F00AtanRatio = q11EdgeS003G035082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082F00AtanRatio q11EdgeS003G035082F00AtanDown q11EdgeS003G035082F00AtanUp q11EdgeS003G035082F00AtanH0 q11EdgeS003G035082F00AtanP6 q11EdgeS003G035082F00AtanSeries
    q11EdgeS003G035082F00AtanDown_exact q11EdgeS003G035082F00AtanUp_exact q11EdgeS003G035082F00AtanH0_exact q11EdgeS003G035082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F00AtanDown = N3.frac (-80752392983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082F00AtanUp = N3.frac (-40376196491) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082F00AtanH0 = N3.frac (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06af7560409271e6
  have hBridge7 : q11EdgeS003G035082F00AtanP6 = N3.frac (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6290d4027aa78760
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-80752392983 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80752392982 rfl
  have hBridge11 : q11EdgeS003G035082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-80752392983 : Int) * (8931460088606801654553969939936572182993266798410638274640364762610655718038853229623715955720158914427035942417852980177493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-721236774987156448175276792172526983015018469748222101761619818304801175566389518061233048073081699433022674701992223050410623827731619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanH0) = N3.frac (-721236774987156448175276792172526983015018469748222101761619818304801175566389518061233048073081699433022674701992223050410623827731619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082F00AtanDown) = N3.frac (80752392983) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-80752392983) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (80752392983 : Int) * (76889105898890580520255190644081470376509007375466026210503387186329040342314310253716332658857961755221315433622652211684914001761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) = N3.frac (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) / (13 : Rat)) = N3.frac (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-721236774987156448175276792172526983015018469748222101761619818304801175566389518061233048073081699433022674701992223050410623827731619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanH0) - (((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) / (13 : Rat))) = N3.frac (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-721236774987156448175276792172526983015018469748222101761619818304801175566389518061233048073081699433022674701992223050410623827731619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6208979295658715621888651746336451778912328335222877981315947804323049310867826025312687731073655403636016116034099462728714280042763426043063 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11334982871388258321690597791558581656188017208803005938319393490141427848573948728161159961138896583815643346030011262285401538906771484813874432458452587912977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanH0) + (((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) / (13 : Rat))) = N3.frac (-11334982871388258321690597791558581656188017208803005938319393490141427848573948728161159961138896583815643346030011262285401538906771484813874432458452587912977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-40376196491 : Int) * 1099511627776 - (-80752392983 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G035082F00AtanUp - q11EdgeS003G035082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11334982871388258321690597791558581656188017208803005938319393490141427848573948728161159961138896583815643346030011262285401538906771484813874432458452587912977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanH0) + (((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F00AtanUp - q11EdgeS003G035082F00AtanDown)) = N3.frac (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082F00AtanSeries.lo = N3.frac (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58b9da163e1969f9
  have hBridge53 : q11EdgeS003G035082F00AtanSeries.hi = N3.frac (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c878ac62f292771e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanH0) - (((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) / (13 : Rat))) = q11EdgeS003G035082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082F00AtanDown * q11EdgeS003G035082F00AtanH0) + (((-q11EdgeS003G035082F00AtanDown) * q11EdgeS003G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G035082F00AtanUp - q11EdgeS003G035082F00AtanDown)) = q11EdgeS003G035082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8c5fccfabfb268ec : q11EdgeS003G035082F00AtanShifted.lo = N3.frac (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7dd62ad8449d2575 : q11EdgeS003G035082F00AtanShifted.hi = N3.frac (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanShifted_exact : atanS q11EdgeS003G035082F00AtanReduced = q11EdgeS003G035082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082F00AtanReduced q11EdgeS003G035082F00AtanRatio q11EdgeS003G035082F00AtanIndex q11EdgeS003G035082F00AtanSeries q11EdgeS003G035082F00AtanShifted
    q11EdgeS003G035082F00AtanIndex_exact q11EdgeS003G035082F00AtanRatio_exact q11EdgeS003G035082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082F00AtanSeries.lo = N3.frac (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58b9da163e1969f9
  have hBridge9 : q11EdgeS003G035082F00AtanSeries.hi = N3.frac (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c878ac62f292771e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11334982871388301349917116706457841344544619320413833800754756584685838368092232686892884275173252000741619686461958459877085655216048194803835128808995066339567 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082F00AtanSeries.lo) = N3.frac (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11334982871247639158241613921495997608971984032560560334983049864650977123327623858186023618780577395403148350189116858173037777578446030749400891646830746935057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082F00AtanSeries.hi) = N3.frac (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082F00AtanShifted.lo = N3.frac (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c5fccfabfb268ec
  have hBridge21 : q11EdgeS003G035082F00AtanShifted.hi = N3.frac (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dd62ad8449d2575
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082F00AtanSeries.lo) = q11EdgeS003G035082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082F00AtanSeries.hi) = q11EdgeS003G035082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_743d54e1701965ab : q11EdgeS003G035082F00AtanPositive.lo = N3.frac (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56e855682806e0cd : q11EdgeS003G035082F00AtanPositive.hi = N3.frac (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082F00AtanPositive_exact : atanP q11EdgeS003G035082F00AtanMagnitude = q11EdgeS003G035082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082F00AtanMagnitude q11EdgeS003G035082F00AtanReduced q11EdgeS003G035082F00AtanShifted q11EdgeS003G035082F00AtanPositive
    q11EdgeS003G035082F00AtanReduced_exact q11EdgeS003G035082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F00AtanMagnitude = N3.frac (4872561222554754558383) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (1 : Int) * 844769744650000000000 < (4872561222554754558383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4027791477904754558382 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082F00AtanShifted.lo = N3.frac (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c5fccfabfb268ec
  have hBridge24 : q11EdgeS003G035082F00AtanShifted.hi = N3.frac (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dd62ad8449d2575
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2531219242291135461977691292762765561401124920003848083251204224691635572100675683674929690665767146982425739077830999297635837998458593067265754833041618036762250786639566783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F00AtanShifted.hi) = N3.frac (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2531219242277720869999167313998953777592989409621396565836767080113673036535224783098731737528481721585856292963630710321634080378197265390042892864847461807261728449262659649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F00AtanShifted.lo) = N3.frac (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082F00AtanPositive.lo = N3.frac (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_743d54e1701965ab
  have hBridge46 : q11EdgeS003G035082F00AtanPositive.hi = N3.frac (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56e855682806e0cd
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082F00AtanShifted.hi) = q11EdgeS003G035082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082F00AtanShifted.lo) = q11EdgeS003G035082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082F00AtanValue_exact : atanI q11EdgeS003G035082F00AtanArgument = q11EdgeS003G035082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082F00AtanArgument q11EdgeS003G035082F00AtanMagnitude q11EdgeS003G035082F00AtanPositive q11EdgeS003G035082F00AtanValue
    q11EdgeS003G035082F00AtanMagnitude_exact q11EdgeS003G035082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F00AtanArgument = N3.frac (4872561222554754558383) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (0 : Int) * 844769744650000000000 ≤ (4872561222554754558383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4872561222554754558383 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082F00AtanPositive.lo = N3.frac (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_743d54e1701965ab
  have hBridge10 : q11EdgeS003G035082F00AtanPositive.hi = N3.frac (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56e855682806e0cd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1538359605723 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10310074465800794618658407285933555168088432865034371819883033204716910725691811952270422790494541809927608593474583758095953466507152189916552764658107612872957197164899991552 rfl
  have hInt13 : (20630153736169361467995277335102632895528307893928078474636578101980981582084025968933676257034120204504251086920022095112593377461273502339838017145573326106722668945506445377 : Int) * 1099511627776 < ((1538359605723 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4434913527467376434816005703426365213071431231366613524344452762872123960213044580201267340387493465958560475178010581765065665603788563092165587868236579127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G035082F00AtanPositive.lo) = N3.frac (1538359605723) 1099511627776 := root129_rdn_cert (1538359605723 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1538359605725 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10314586415851824639710057379427192710612406119496584790972521149450502227047592723513665182723663639512422709442545107320258295612408056466250559037288794013317128443444330495 rfl
  have hInt17 : (20630153736182776060047526253832785534603815469257329593956814567040949044370614299347819383600929912563178983688632560468025980424797801716365974774322186101266783045515073471 : Int) * 1099511627776 ≤ (1538359605725 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4430401577416346413764355609932727670547457976904400553254964818138532458857263808958024948158371636373746359210049232540760836498532696542467793489055397986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G035082F00AtanPositive.hi) = N3.frac (1538359605725) 1099511627776 := root129_rup_cert (1538359605725 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082F00AtanValue.lo = N3.frac (1538359605723) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082F00AtanValue.hi = N3.frac (1538359605725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1538359605723 : Int) * 1099511627776 = (1538359605723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082F00AtanPositive.lo) = q11EdgeS003G035082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1538359605725 : Int) * 1099511627776 = (1538359605725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082F00AtanPositive.hi) = q11EdgeS003G035082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082F00 : EV := ⟨⟨((432600509579 : Rat) / 549755813888), ((432600509581 : Rat) / 549755813888)⟩, ⟨((1143243421131 : Rat) / 1099511627776), ((285810855283 : Rat) / 274877906944)⟩, ⟨((1538359605723 : Rat) / 1099511627776), ((1538359605725 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082F00AtU_exact : edge q11EdgeS003G035082F00U q11EdgeS003G035082Y = q11EdgeS003G035082F00 := by
  refine q11Edge082_exact q11EdgeS003G035082F00U q11EdgeS003G035082Y q11EdgeS003G035082F00LogArgument q11EdgeS003G035082F00AtanArgument q11EdgeS003G035082F00LogValue q11EdgeS003G035082F00AtanValue q11EdgeS003G035082F00
    q11EdgeS003G035082F00LogArgument_exact q11EdgeS003G035082F00AtanArgument_exact q11EdgeS003G035082F00LogValue_exact q11EdgeS003G035082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082F00U = N3.frac (14617683667664263675149) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (14617683667664263675149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14617683667664263675149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082F00LogValue.lo = N3.frac (1143243421131) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082F00LogValue.hi = N3.frac (285810855283) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1143243421131 : Int) * (1099511627776 : Int) = (1143243421131 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) = N3.frac (1143243421131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (285810855283 : Int) * (274877906944 : Int) = (285810855283 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) = N3.frac (285810855283) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082F00AtanValue.lo = N3.frac (1538359605723) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082F00AtanValue.hi = N3.frac (1538359605725) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1143243421131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (43731793355 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) - (1 : Rat)) = N3.frac (43731793355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14617683667664263675149 : Int) * (43731793355 : Int) * (1153376801536636003046052069376000 : Int) = (127851504296610414911969783366979 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) - (1 : Rat))) = N3.frac (127851504296610414911969783366979) (1153376801536636003046052069376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1538359605723 : Int) * (9010756262004968773797281792 : Int) = (6091685865499187759212265625 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.lo) = N3.frac (6091685865499187759212265625) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((127851504296610414911969783366979 : Int) * 9010756262004968773797281792 + (6091685865499187759212265625 : Int) * 1153376801536636003046052069376000) * (1153376801536636003046052069376000 : Int) = (907587295080506448091139783366979 : Int) * 1153376801536636003046052069376000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.lo)) = N3.frac (907587295080506448091139783366979) (1153376801536636003046052069376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((285810855283 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (10932948339 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) - (1 : Rat)) = N3.frac (10932948339) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14617683667664263675149 : Int) * (10932948339 : Int) * (1441721001920795003807565086720000 : Int) = (159814380374417439556878295127511 : Int) * 5244950450726883005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) - (1 : Rat))) = N3.frac (159814380374417439556878295127511) (1441721001920795003807565086720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1538359605725 : Int) * (9010756262004968773797281792 : Int) = (6091685865507107475568359375 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.hi) = N3.frac (6091685865507107475568359375) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1441721001920795003807565086720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((159814380374417439556878295127511 : Int) * 9010756262004968773797281792 + (6091685865507107475568359375 : Int) * 1441721001920795003807565086720000) * (1441721001920795003807565086720000 : Int) = (1134484118855554635647815795127511 : Int) * 1441721001920795003807565086720000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.hi)) = N3.frac (1134484118855554635647815795127511) (1441721001920795003807565086720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1153376801536636003046052069376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (865201019158 : Int) * 1153376801536636003046052069376000 ≤ (907587295080506448091139783366979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92711396833308380528969152200704 rfl
  have hInt80 : (907587295080506448091139783366979 : Int) * 1099511627776 < ((865201019158 : Int)+1) * 1153376801536636003046052069376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060665404703327622517082917175295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.lo))) = N3.frac (865201019158) 1099511627776 := root129_rdn_cert (865201019158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1441721001920795003807565086720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((865201019162 : Int)-1) * 1441721001920795003807565086720000 < (1134484118855554635647815795127511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202055766770352607668002447425535 rfl
  have hInt84 : (1134484118855554635647815795127511 : Int) * 1099511627776 ≤ (865201019162 : Int) * 1441721001920795003807565086720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239665235150442396139562639294464 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.hi))) = N3.frac (865201019162) 1099511627776 := root129_rup_cert (865201019162 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082F00.g.lo = N3.frac (432600509579) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (865201019158 : Int) * 549755813888 = (432600509579 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.lo))) = q11EdgeS003G035082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082F00.g.hi = N3.frac (432600509581) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (865201019162 : Int) * 549755813888 = (432600509581 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082F00AtanValue.hi))) = q11EdgeS003G035082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082F00.l.lo = N3.frac (1143243421131) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1143243421131 : Int) * 1099511627776 = (1143243421131 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.lo) = q11EdgeS003G035082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082F00.l.hi = N3.frac (285810855283) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (285810855283 : Int) * 274877906944 = (285810855283 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082F00LogValue.hi) = q11EdgeS003G035082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082F00.a.lo = N3.frac (1538359605723) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1538359605723 : Int) * 1099511627776 = (1538359605723 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082F00AtanValue.lo = q11EdgeS003G035082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082F00.a.hi = N3.frac (1538359605725) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1538359605725 : Int) * 1099511627776 = (1538359605725 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082F00AtanValue.hi = q11EdgeS003G035082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082F00_exact : edge (q11EdgeS003G035082X + frequencyEdge 0) q11EdgeS003G035082Y = q11EdgeS003G035082F00 := by
  rw [q11EdgeS003G035082F00U_exact]
  exact q11EdgeS003G035082F00AtU_exact

end Li2Lean.P0.Q11Data
end
