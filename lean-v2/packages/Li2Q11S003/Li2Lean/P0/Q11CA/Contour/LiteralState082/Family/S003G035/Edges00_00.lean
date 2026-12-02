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
def q11EdgeS003G035082P00U : Rat := ((10683970829619101421399 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082P00LogArgument : Rat := ((120569955981436106126824491309520262175117201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082P00AtanArgument : Rat := ((3561323609873033807133 : Rat) / 844769744650000000000)
theorem q11EdgeS003G035082P00U_exact : q11EdgeS003G035082X - pinnedEdge 0 = q11EdgeS003G035082P00U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (8 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (10683970829619101421399 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 0) = N3.frac (10683970829619101421399) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P00U = N3.frac (10683970829619101421399) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10683970829619101421399 : Int) * 5244950450726883005000 = (10683970829619101421399 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 0) = q11EdgeS003G035082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P00LogArgument_exact : q11EdgeS003G035082P00U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P00LogArgument := by
  have hBridge1 : q11EdgeS003G035082P00U = N3.frac (10683970829619101421399) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10683970829619101421399 : Int) * (10683970829619101421399 : Int) * (27509505230580133188872563402957830025000000 : Int) = (114147232688151870294221991309520262175117201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082P00U * q11EdgeS003G035082P00U) = N3.frac (114147232688151870294221991309520262175117201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00U ^ 2) = (q11EdgeS003G035082P00U * q11EdgeS003G035082P00U) := pow_two q11EdgeS003G035082P00U
  have hBridge8 : (q11EdgeS003G035082P00U ^ 2) = N3.frac (114147232688151870294221991309520262175117201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((114147232688151870294221991309520262175117201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (120569955981436106126824491309520262175117201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P00U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (120569955981436106126824491309520262175117201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P00LogArgument = N3.frac (120569955981436106126824491309520262175117201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120569955981436106126824491309520262175117201 : Int) * 27509505230580133188872563402957830025000000 = (120569955981436106126824491309520262175117201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P00U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P00AtanArgument_exact : q11EdgeS003G035082P00U / q11EdgeS003G035082Y = q11EdgeS003G035082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P00U = N3.frac (10683970829619101421399) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10683970829619101421399 : Int) * 1048990090145376601 * (844769744650000000000 : Int) = (3561323609873033807133 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P00U / q11EdgeS003G035082Y) = N3.frac (3561323609873033807133) (844769744650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P00AtanArgument = N3.frac (3561323609873033807133) (844769744650000000000) := rfl
  have hInt10 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3561323609873033807133 : Int) * 844769744650000000000 = (3561323609873033807133 : Int) * 844769744650000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P00U / q11EdgeS003G035082Y) = q11EdgeS003G035082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P00LogK : Int := 2
def q11EdgeS003G035082P00LogDown : Rat := ((1204747844889 : Rat) / 1099511627776)
def q11EdgeS003G035082P00LogUp : Rat := ((602373922445 : Rat) / 549755813888)
def q11EdgeS003G035082P00LogY : Rat := ((105236217113 : Rat) / 2304259472665)
theorem q11EdgeS003G035082P00LogK_exact : logRed q11EdgeS003G035082P00LogArgument = q11EdgeS003G035082P00LogK := by
  have hBridge1 : q11EdgeS003G035082P00LogArgument = N3.frac (120569955981436106126824491309520262175117201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11420810518743447196208905766702299687722801 : Int) * 120569955981436106126824491309520262175117201 + (-50055666576893245558645635593978245727731319 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P00LogArgument.num = (120569955981436106126824491309520262175117201 : Int) ∧ q11EdgeS003G035082P00LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (11420810518743447196208905766702299687722801) (-50055666576893245558645635593978245727731319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 120569955981436106126824491309520262175117201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (120569955981436106126824491309520262175117201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 120569955981436106126824491309520262175117201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (120569955981436106126824491309520262175117201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (120569955981436106126824491309520262175117201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P00LogArgument / pow2z (2 : Int)) = N3.frac (120569955981436106126824491309520262175117201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (110038020922320532755490253611831320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110038020922320532755490253611831320099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (120569955981436106126824491309520262175117201 : Int) * 3 ≤ (4 : Int) * 110038020922320532755490253611831320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78442215744973812641487540518764493874648397 rfl
  have hBridge42 : (q11EdgeS003G035082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (110038020922320532755490253611831320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110038020922320532755490253611831320099999999 rfl
  have hInt45 : (2 : Int) * 110038020922320532755490253611831320100000000 ≤ (120569955981436106126824491309520262175117201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141633826099667252869492966704898146325351603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 120569955981436106126824491309520262175117201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G035082P00LogDown_exact : rdn (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK) = q11EdgeS003G035082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogArgument = N3.frac (120569955981436106126824491309520262175117201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (110038020922320532755490253611831320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120569955981436106126824491309520262175117201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (120569955981436106126824491309520262175117201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK) = N3.frac (120569955981436106126824491309520262175117201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (110038020922320532755490253611831320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1204747844889 : Int) * 110038020922320532755490253611831320100000000 ≤ (120569955981436106126824491309520262175117201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13126771592667316095958066750488066186974976 rfl
  have hInt18 : (120569955981436106126824491309520262175117201 : Int) * 1099511627776 < ((1204747844889 : Int)+1) * 110038020922320532755490253611831320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96911249329653216659532186861343253913025023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK)) = N3.frac (1204747844889) 1099511627776 := root129_rdn_cert (1204747844889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P00LogDown = N3.frac (1204747844889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1204747844889 : Int) * 1099511627776 = (1204747844889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK)) = q11EdgeS003G035082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P00LogUp_exact : rup (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK) = q11EdgeS003G035082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogArgument = N3.frac (120569955981436106126824491309520262175117201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (110038020922320532755490253611831320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120569955981436106126824491309520262175117201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (120569955981436106126824491309520262175117201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK) = N3.frac (120569955981436106126824491309520262175117201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (110038020922320532755490253611831320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1204747844890 : Int)-1) * 110038020922320532755490253611831320100000000 < (120569955981436106126824491309520262175117201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13126771592667316095958066750488066186974975 rfl
  have hInt18 : (120569955981436106126824491309520262175117201 : Int) * 1099511627776 ≤ (1204747844890 : Int) * 110038020922320532755490253611831320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96911249329653216659532186861343253913025024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK)) = N3.frac (1204747844890) 1099511627776 := root129_rup_cert (1204747844890 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P00LogUp = N3.frac (602373922445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1204747844890 : Int) * 549755813888 = (602373922445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P00LogArgument / pow2z q11EdgeS003G035082P00LogK)) = q11EdgeS003G035082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P00LogY_exact : logCoordinate q11EdgeS003G035082P00LogDown = q11EdgeS003G035082P00LogY := by
  have hBridge1 : q11EdgeS003G035082P00LogDown = N3.frac (1204747844889) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1204747844889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (105236217113 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P00LogDown - (1 : Rat)) = N3.frac (105236217113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1204747844889 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2304259472665 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P00LogDown + (1 : Rat)) = N3.frac (2304259472665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105236217113 : Int) * 1099511627776 * (2304259472665 : Int) = (105236217113 : Int) * 1099511627776 * (2304259472665 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P00LogDown - (1 : Rat)) / (q11EdgeS003G035082P00LogDown + (1 : Rat))) = N3.frac (105236217113) (2304259472665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P00LogDown = ((q11EdgeS003G035082P00LogDown - (1 : Rat)) / (q11EdgeS003G035082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P00LogDown = N3.frac (105236217113) (2304259472665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt23 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105236217113 : Int) * 2304259472665 = (105236217113 : Int) * 2304259472665 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P00LogDown = q11EdgeS003G035082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P00LogH0 : Rat := ((2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812 : Rat) / 2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125)
def q11EdgeS003G035082P00LogH1 : Rat := ((183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023 : Rat) / 550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125)
def q11EdgeS003G035082P00LogH2 : Rat := ((20777778735711221518430671493720660433928947441792952615716986861033095028192 : Rat) / 103734095318957821248974073569805999614320817305218300674370239529877117453125)
def q11EdgeS003G035082P00LogH3 : Rat := ((2795541174857969502948481499033362723765124175542543 : Rat) / 19537039776311719475021208274482209152385245900783125)
def q11EdgeS003G035082P00LogH4 : Rat := ((58505400843560512970717396 : Rat) / 525651560019272004338020275)
def q11EdgeS003G035082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P00LogP1 : Rat := ((11074661392254474054769 : Rat) / 5309611717366383882202225)
def q11EdgeS003G035082P00LogP2 : Rat := ((122648124953091805643296632601446576011643361 : Rat) / 28191976589194400396856000396078223885115794950625)
def q11EdgeS003G035082P00LogP3 : Rat := ((1358286454250408396656013180380006289269073859472432966228809238609 : Rat) / 149688449233705369767639355800585858029322968694398702271818527460140140625)
def q11EdgeS003G035082P00LogP4 : Rat := ((15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321 : Rat) / 794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625)
def q11EdgeS003G035082P00LogP5 : Rat := ((166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849 : Rat) / 4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625)
def q11EdgeS003G035082P00LogP6 : Rat := ((1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881 : Rat) / 22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625)
theorem q11EdgeS003G035082P00LogH6_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 6 0 = q11EdgeS003G035082P00LogH6 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P00LogH5_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 5 1 = q11EdgeS003G035082P00LogH5 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11074661392254474054769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5309611717366383882202225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH6)) = q11EdgeS003G035082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 5 0 q11EdgeS003G035082P00LogH6 q11EdgeS003G035082P00LogH5 q11EdgeS003G035082P00LogH6_exact hBridge32
theorem q11EdgeS003G035082P00LogH4_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 4 2 = q11EdgeS003G035082P00LogH4 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH4 = N3.frac (58505400843560512970717396) (525651560019272004338020275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58405728891030222704224475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11074661392254474054769 : Int) * (1 : Int) * (58405728891030222704224475 : Int) = (11074661392254474054769 : Int) * 5309611717366383882202225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH5) = N3.frac (11074661392254474054769) (58405728891030222704224475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58405728891030222704224475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (525651560019272004338020275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58405728891030222704224475 + (11074661392254474054769 : Int) * 9) * (525651560019272004338020275 : Int) = (58505400843560512970717396 : Int) * 9 * 58405728891030222704224475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH5)) = N3.frac (58505400843560512970717396) (525651560019272004338020275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (525651560019272004338020275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525651560019272004338020275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58505400843560512970717396 : Int) * 525651560019272004338020275 = (58505400843560512970717396 : Int) * 525651560019272004338020275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH5)) = q11EdgeS003G035082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 4 1 q11EdgeS003G035082P00LogH5 q11EdgeS003G035082P00LogH4 q11EdgeS003G035082P00LogH5_exact hBridge32
theorem q11EdgeS003G035082P00LogH3_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 3 3 = q11EdgeS003G035082P00LogH3 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH3 = N3.frac (2795541174857969502948481499033362723765124175542543) (19537039776311719475021208274482209152385245900783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P00LogH4 = N3.frac (58505400843560512970717396) (525651560019272004338020275) := rfl
  have hInt19 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (525651560019272004338020275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2791005682330245639288744039211744164626463700111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11074661392254474054769 : Int) * (58505400843560512970717396 : Int) * (2791005682330245639288744039211744164626463700111875 : Int) = (647927503960551951391065688802651305522925061524 : Int) * 5309611717366383882202225 * 525651560019272004338020275 := rfl
  have hBridge23 : ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH4) = N3.frac (647927503960551951391065688802651305522925061524) (2791005682330245639288744039211744164626463700111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2791005682330245639288744039211744164626463700111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19537039776311719475021208274482209152385245900783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2791005682330245639288744039211744164626463700111875 + (647927503960551951391065688802651305522925061524 : Int) * 7) * (19537039776311719475021208274482209152385245900783125 : Int) = (2795541174857969502948481499033362723765124175542543 : Int) * 7 * 2791005682330245639288744039211744164626463700111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH4)) = N3.frac (2795541174857969502948481499033362723765124175542543) (19537039776311719475021208274482209152385245900783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19537039776311719475021208274482209152385245900783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19537039776311719475021208274482209152385245900783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2795541174857969502948481499033362723765124175542543 : Int) * 19537039776311719475021208274482209152385245900783125 = (2795541174857969502948481499033362723765124175542543 : Int) * 19537039776311719475021208274482209152385245900783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH4)) = q11EdgeS003G035082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 3 2 q11EdgeS003G035082P00LogH4 q11EdgeS003G035082P00LogH3 q11EdgeS003G035082P00LogH4_exact hBridge32
theorem q11EdgeS003G035082P00LogH2_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 2 4 = q11EdgeS003G035082P00LogH2 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH2 = N3.frac (20777778735711221518430671493720660433928947441792952615716986861033095028192) (103734095318957821248974073569805999614320817305218300674370239529877117453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P00LogH3 = N3.frac (2795541174857969502948481499033362723765124175542543) (19537039776311719475021208274482209152385245900783125) := rfl
  have hInt19 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19537039776311719475021208274482209152385245900783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11074661392254474054769 : Int) * (2795541174857969502948481499033362723765124175542543 : Int) * (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) = (30959671919657268635856779759460511064783980749292480842938955057671537567 : Int) * 5309611717366383882202225 * 19537039776311719475021208274482209152385245900783125 := rfl
  have hBridge23 : ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH3) = N3.frac (30959671919657268635856779759460511064783980749292480842938955057671537567) (103734095318957821248974073569805999614320817305218300674370239529877117453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 103734095318957821248974073569805999614320817305218300674370239529877117453125 + (30959671919657268635856779759460511064783980749292480842938955057671537567 : Int) * 5) * (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) = (20777778735711221518430671493720660433928947441792952615716986861033095028192 : Int) * 5 * 103734095318957821248974073569805999614320817305218300674370239529877117453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH3)) = N3.frac (20777778735711221518430671493720660433928947441792952615716986861033095028192) (103734095318957821248974073569805999614320817305218300674370239529877117453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20777778735711221518430671493720660433928947441792952615716986861033095028192 : Int) * 103734095318957821248974073569805999614320817305218300674370239529877117453125 = (20777778735711221518430671493720660433928947441792952615716986861033095028192 : Int) * 103734095318957821248974073569805999614320817305218300674370239529877117453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH3)) = q11EdgeS003G035082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 2 3 q11EdgeS003G035082P00LogH3 q11EdgeS003G035082P00LogH2 q11EdgeS003G035082P00LogH3_exact hBridge32
theorem q11EdgeS003G035082P00LogH1_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 1 5 = q11EdgeS003G035082P00LogH1 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH1 = N3.frac (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023) (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P00LogH2 = N3.frac (20777778735711221518430671493720660433928947441792952615716986861033095028192) (103734095318957821248974073569805999614320817305218300674370239529877117453125) := rfl
  have hInt19 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103734095318957821248974073569805999614320817305218300674370239529877117453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11074661392254474054769 : Int) * (20777778735711221518430671493720660433928947441792952615716986861033095028192 : Int) * (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) = (230106863981187042215293314980992186580997399487672065868123669051944673067663283179389712607047648 : Int) * 5309611717366383882202225 * 103734095318957821248974073569805999614320817305218300674370239529877117453125 := rfl
  have hBridge23 : ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH2) = N3.frac (230106863981187042215293314980992186580997399487672065868123669051944673067663283179389712607047648) (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 + (230106863981187042215293314980992186580997399487672065868123669051944673067663283179389712607047648 : Int) * 3) * (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) = (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023 : Int) * 3 * 550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH2)) = N3.frac (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023) (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023 : Int) * 550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 = (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023 : Int) * 550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH2)) = q11EdgeS003G035082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 1 4 q11EdgeS003G035082P00LogH2 q11EdgeS003G035082P00LogH1 q11EdgeS003G035082P00LogH2_exact hBridge32
theorem q11EdgeS003G035082P00LogH0_exact : hsum (q11EdgeS003G035082P00LogY ^ 2) 0 6 = q11EdgeS003G035082P00LogH0 := by
  have hBridge1 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt2 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge6 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge8 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P00LogH0 = N3.frac (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812) (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P00LogH1 = N3.frac (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023) (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125) := rfl
  have hInt19 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11074661392254474054769 : Int) * (183826029529294453872895205789914128174257062304168617603591427849718235178867147693179486582009782023 : Int) * (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) = (2035811032119508176412282898968235937049564269944137527681181596682495459755504324934941782829614743412671413896614653617687 : Int) * 5309611717366383882202225 * 550787767995939800492039737424799407963028194714042836613169912541998871517398453230000290608208203125 := rfl
  have hBridge23 : ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH1) = N3.frac (2035811032119508176412282898968235937049564269944137527681181596682495459755504324934941782829614743412671413896614653617687) (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 + (2035811032119508176412282898968235937049564269944137527681181596682495459755504324934941782829614743412671413896614653617687 : Int) * 1) * (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) = (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812 : Int) * 1 * 2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH1)) = N3.frac (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812) (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812 : Int) * 2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 = (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812 : Int) * 2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P00LogY ^ 2) * q11EdgeS003G035082P00LogH1)) = q11EdgeS003G035082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 0 5 q11EdgeS003G035082P00LogH1 q11EdgeS003G035082P00LogH0 q11EdgeS003G035082P00LogH1_exact hBridge32
theorem q11EdgeS003G035082P00LogP0_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P00LogP0 := by
  have hBridge1 : q11EdgeS003G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P00LogP1_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P00LogP1 := by
  have hBridge1 : q11EdgeS003G035082P00LogP1 = N3.frac (11074661392254474054769) (5309611717366383882202225) := rfl
  have hBridge2 : q11EdgeS003G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt4 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge8 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge10 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11074661392254474054769 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 1 * 5309611717366383882202225 := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogP0 * (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11074661392254474054769 : Int) * 5309611717366383882202225 = (11074661392254474054769 : Int) * 5309611717366383882202225 := rfl
  have hBridge19 : (q11EdgeS003G035082P00LogP0 * (q11EdgeS003G035082P00LogY ^ 2)) = q11EdgeS003G035082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 0 q11EdgeS003G035082P00LogP0 q11EdgeS003G035082P00LogP1 q11EdgeS003G035082P00LogP0_exact hBridge19
theorem q11EdgeS003G035082P00LogP2_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P00LogP2 := by
  have hBridge1 : q11EdgeS003G035082P00LogP2 = N3.frac (122648124953091805643296632601446576011643361) (28191976589194400396856000396078223885115794950625) := rfl
  have hBridge2 : q11EdgeS003G035082P00LogP1 = N3.frac (11074661392254474054769) (5309611717366383882202225) := rfl
  have hBridge3 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt4 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge8 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge10 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge9.trans hBridge8
  have hInt11 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28191976589194400396856000396078223885115794950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11074661392254474054769 : Int) * (11074661392254474054769 : Int) * (28191976589194400396856000396078223885115794950625 : Int) = (122648124953091805643296632601446576011643361 : Int) * 5309611717366383882202225 * 5309611717366383882202225 := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogP1 * (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (122648124953091805643296632601446576011643361) (28191976589194400396856000396078223885115794950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28191976589194400396856000396078223885115794950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28191976589194400396856000396078223885115794950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122648124953091805643296632601446576011643361 : Int) * 28191976589194400396856000396078223885115794950625 = (122648124953091805643296632601446576011643361 : Int) * 28191976589194400396856000396078223885115794950625 := rfl
  have hBridge19 : (q11EdgeS003G035082P00LogP1 * (q11EdgeS003G035082P00LogY ^ 2)) = q11EdgeS003G035082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 1 q11EdgeS003G035082P00LogP1 q11EdgeS003G035082P00LogP2 q11EdgeS003G035082P00LogP1_exact hBridge19
theorem q11EdgeS003G035082P00LogP3_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P00LogP3 := by
  have hBridge1 : q11EdgeS003G035082P00LogP3 = N3.frac (1358286454250408396656013180380006289269073859472432966228809238609) (149688449233705369767639355800585858029322968694398702271818527460140140625) := rfl
  have hBridge2 : q11EdgeS003G035082P00LogP2 = N3.frac (122648124953091805643296632601446576011643361) (28191976589194400396856000396078223885115794950625) := rfl
  have hBridge3 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt4 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge8 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge10 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge9.trans hBridge8
  have hInt11 : (28191976589194400396856000396078223885115794950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149688449233705369767639355800585858029322968694398702271818527460140140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122648124953091805643296632601446576011643361 : Int) * (11074661392254474054769 : Int) * (149688449233705369767639355800585858029322968694398702271818527460140140625 : Int) = (1358286454250408396656013180380006289269073859472432966228809238609 : Int) * 28191976589194400396856000396078223885115794950625 * 5309611717366383882202225 := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogP2 * (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (1358286454250408396656013180380006289269073859472432966228809238609) (149688449233705369767639355800585858029322968694398702271818527460140140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149688449233705369767639355800585858029322968694398702271818527460140140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149688449233705369767639355800585858029322968694398702271818527460140140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1358286454250408396656013180380006289269073859472432966228809238609 : Int) * 149688449233705369767639355800585858029322968694398702271818527460140140625 = (1358286454250408396656013180380006289269073859472432966228809238609 : Int) * 149688449233705369767639355800585858029322968694398702271818527460140140625 := rfl
  have hBridge19 : (q11EdgeS003G035082P00LogP2 * (q11EdgeS003G035082P00LogY ^ 2)) = q11EdgeS003G035082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 2 q11EdgeS003G035082P00LogP2 q11EdgeS003G035082P00LogP3 q11EdgeS003G035082P00LogP2_exact hBridge19
theorem q11EdgeS003G035082P00LogP4_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P00LogP4 := by
  have hBridge1 : q11EdgeS003G035082P00LogP4 = N3.frac (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321) (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625) := rfl
  have hBridge2 : q11EdgeS003G035082P00LogP3 = N3.frac (1358286454250408396656013180380006289269073859472432966228809238609) (149688449233705369767639355800585858029322968694398702271818527460140140625) := rfl
  have hBridge3 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt4 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge8 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge10 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge9.trans hBridge8
  have hInt11 : (149688449233705369767639355800585858029322968694398702271818527460140140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1358286454250408396656013180380006289269073859472432966228809238609 : Int) * (11074661392254474054769 : Int) * (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 : Int) = (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321 : Int) * 149688449233705369767639355800585858029322968694398702271818527460140140625 * 5309611717366383882202225 := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogP3 * (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321) (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321 : Int) * 794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 = (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321 : Int) * 794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 := rfl
  have hBridge19 : (q11EdgeS003G035082P00LogP3 * (q11EdgeS003G035082P00LogY ^ 2)) = q11EdgeS003G035082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 3 q11EdgeS003G035082P00LogP3 q11EdgeS003G035082P00LogP4 q11EdgeS003G035082P00LogP3_exact hBridge19
theorem q11EdgeS003G035082P00LogP5_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P00LogP5 := by
  have hBridge1 : q11EdgeS003G035082P00LogP5 = N3.frac (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849) (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625) := rfl
  have hBridge2 : q11EdgeS003G035082P00LogP4 = N3.frac (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321) (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625) := rfl
  have hBridge3 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt4 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge8 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge10 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge9.trans hBridge8
  have hInt11 : (794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15042562554509220832229880312568847315002603767783809617695527629049799213299439855376321 : Int) * (11074661392254474054769 : Int) * (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 : Int) = (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849 : Int) * 794787544005685137795151136255121800812450497422861236094040277838382209981815949826840246187890625 * 5309611717366383882202225 := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogP4 * (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849) (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849 : Int) * 4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 = (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849 : Int) * 4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 := rfl
  have hBridge19 : (q11EdgeS003G035082P00LogP4 * (q11EdgeS003G035082P00LogY ^ 2)) = q11EdgeS003G035082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 4 q11EdgeS003G035082P00LogP4 q11EdgeS003G035082P00LogP5 q11EdgeS003G035082P00LogP4_exact hBridge19
theorem q11EdgeS003G035082P00LogP6_exact : (q11EdgeS003G035082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P00LogP6 := by
  have hBridge1 : q11EdgeS003G035082P00LogP6 = N3.frac (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881) (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625) := rfl
  have hBridge2 : q11EdgeS003G035082P00LogP5 = N3.frac (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849) (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625) := rfl
  have hBridge3 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hInt4 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge8 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge10 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge9.trans hBridge8
  have hInt11 : (4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166591286762996105346060652776363488024461158017270260962351562770912029642320450821995820580652887349259724849 : Int) * (11074661392254474054769 : Int) * (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 : Int) = (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881 : Int) * 4220013256469436268148668680787700285924414186892590696177936270149400721971706662016818811767036333660340962364252431640625 * 5309611717366383882202225 := rfl
  have hBridge15 : (q11EdgeS003G035082P00LogP5 * (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881) (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881 : Int) * 22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 = (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881 : Int) * 22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 := rfl
  have hBridge19 : (q11EdgeS003G035082P00LogP5 * (q11EdgeS003G035082P00LogY ^ 2)) = q11EdgeS003G035082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00LogY ^ 2) 5 q11EdgeS003G035082P00LogP5 q11EdgeS003G035082P00LogP6 q11EdgeS003G035082P00LogP5_exact hBridge19
def q11EdgeS003G035082P00LogPositive : QI := ⟨((1624746729653 : Rat) / 1099511627776), ((812373364827 : Rat) / 549755813888)⟩
theorem q11EdgeS003G035082P00LogPositive_exact : logPos q11EdgeS003G035082P00LogArgument q11EdgeS003G035082P00LogK = q11EdgeS003G035082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P00LogArgument q11EdgeS003G035082P00LogK q11EdgeS003G035082P00LogDown q11EdgeS003G035082P00LogUp q11EdgeS003G035082P00LogY q11EdgeS003G035082P00LogH0 q11EdgeS003G035082P00LogP6 q11EdgeS003G035082P00LogPositive
    q11EdgeS003G035082P00LogDown_exact q11EdgeS003G035082P00LogUp_exact q11EdgeS003G035082P00LogY_exact q11EdgeS003G035082P00LogH0_exact q11EdgeS003G035082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P00LogDown = N3.frac (1204747844889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P00LogUp = N3.frac (602373922445) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082P00LogY = N3.frac (105236217113) (2304259472665) := rfl
  have hBridge7 : q11EdgeS003G035082P00LogH0 = N3.frac (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812) (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125) := rfl
  have hBridge8 : q11EdgeS003G035082P00LogP6 = N3.frac (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881) (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1204747844889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204747844888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2304259472665 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2304259472664 rfl
  have hInt15 : (0 : Int) * 2304259472665 ≤ (105236217113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105236217113 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105236217113 : Int) * (2926504997765438842003439678684844534082668595786509489978991016810217195786148221102590378337385793970028958332323549780570812 : Int) * (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) = (307974315327123301824797281918877257691375040636615949683863996453716649532437122913950929301417943379071853673957631490471013480702705756 : Int) * 2304259472665 * 2924469186733319333827027395785876298145619031516565352451309835213534700326392716777655436554556179226616286918426935126953125 := rfl
  have hBridge21 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0) = N3.frac (307974315327123301824797281918877257691375040636615949683863996453716649532437122913950929301417943379071853673957631490471013480702705756) (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (307974315327123301824797281918877257691375040636615949683863996453716649532437122913950929301417943379071853673957631490471013480702705756 : Int) * (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) = (615948630654246603649594563837754515382750081273231899367727992907433299064874245827901858602835886758143707347915262980942026961405411512 : Int) * 1 * 6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) = N3.frac (615948630654246603649594563837754515382750081273231899367727992907433299064874245827901858602835886758143707347915262980942026961405411512) (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (51630693653992262307847065400707667468132355423630726446441881245301410194493244298601841471896091293278884278532525524706050787936405677145754604482681884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105236217113 : Int) * (1844942091800146782354147566227077463235962552457662832646519613585892369539763675241672584452640889196502054802856836260830296254881 : Int) * (51630693653992262307847065400707667468132355423630726446441881245301410194493244298601841471896091293278884278532525524706050787936405677145754604482681884765625 : Int) = (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * 2304259472665 * 22406631833991589701597050980526740161353700715667716899602203092111644420849754353852019156019985996839853107755402646793897188249667764394775390625 := rfl
  have hBridge31 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) = N3.frac (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553) (51630693653992262307847065400707667468132355423630726446441881245301410194493244298601841471896091293278884278532525524706050787936405677145754604482681884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2304259472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (105236217113 : Int) * (105236217113 : Int) * (5309611717366383882202225 : Int) = (11074661392254474054769 : Int) * 2304259472665 * 2304259472665 := rfl
  have hBridge36 : (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) = N3.frac (11074661392254474054769) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082P00LogY ^ 2) = (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogY) := pow_two q11EdgeS003G035082P00LogY
  have hBridge38 : (q11EdgeS003G035082P00LogY ^ 2) = N3.frac (11074661392254474054769) (5309611717366383882202225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5309611717366383882202225 - (11074661392254474054769 : Int) * 1) * (5309611717366383882202225 : Int) = (5298537055974129408147456 : Int) * 1 * 5309611717366383882202225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2)) = N3.frac (5298537055974129408147456) (5309611717366383882202225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (51630693653992262307847065400707667468132355423630726446441881245301410194493244298601841471896091293278884278532525524706050787936405677145754604482681884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5309611717366383882202225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (51523003585470867585937567629582138250992146919715253019116800777689085719620478633633745522370317794887999136990579508920232311124627362657969006182400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5298537055974129408147456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * 5309611717366383882202225 * (51523003585470867585937567629582138250992146919715253019116800777689085719620478633633745522370317794887999136990579508920232311124627362657969006182400000000000 : Int) = (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * 51630693653992262307847065400707667468132355423630726446441881245301410194493244298601841471896091293278884278532525524706050787936405677145754604482681884765625 * (5298537055974129408147456 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))) = N3.frac (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553) (51523003585470867585937567629582138250992146919715253019116800777689085719620478633633745522370317794887999136990579508920232311124627362657969006182400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51523003585470867585937567629582138250992146919715253019116800777689085719620478633633745522370317794887999136990579508920232311124627362657969006182400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * (25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 : Int) = (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * 1 * 51523003585470867585937567629582138250992146919715253019116800777689085719620478633633745522370317794887999136990579508920232311124627362657969006182400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2)))) = N3.frac (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553) (25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G035082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G035082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G035082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((602373922445 : Int) * 1099511627776 - (1204747844889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G035082P00LogUp - q11EdgeS003G035082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1204747844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1204747844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1204747844889 : Int) = (1 : Int) * 1099511627776 * (1204747844889 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082P00LogUp - q11EdgeS003G035082P00LogDown) / q11EdgeS003G035082P00LogDown) = N3.frac (1) (1204747844889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5950906914121885206175789061216736967989592969227111723707990489823089400616165282184697607833771705309563900322411933280286831934894460386995420214067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((615948630654246603649594563837754515382750081273231899367727992907433299064874245827901858602835886758143707347915262980942026961405411512 : Int) * 25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 - (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * 6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125) * (5950906914121885206175789061216736967989592969227111723707990489823089400616165282184697607833771705309563900322411933280286831934894460386995420214067200000000000 : Int) = (543937774016341321412546879107078584937693786888912248007030889343548269611131939521498464592543705041470984390323088199626583037997186017397039192483651052273169 : Int) * 6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 * 25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) = N3.frac (543937774016341321412546879107078584937693786888912248007030889343548269611131939521498464592543705041470984390323088199626583037997186017397039192483651052273169) (5950906914121885206175789061216736967989592969227111723707990489823089400616165282184697607833771705309563900322411933280286831934894460386995420214067200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5950906914121885206175789061216736967989592969227111723707990489823089400616165282184697607833771705309563900322411933280286831934894460386995420214067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((543937774016341321412546879107078584937693786888912248007030889343548269611131939521498464592543705041470984390323088199626583037997186017397039192483651052273169 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5950906914121885206175789061216736967989592969227111723707990489823089400616165282184697607833771705309563900322411933280286831934894460386995420214067200000000000) * (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 : Int) = (85875453834110155878720388090512205777533462215861141688015840422585277365426452764450163236404692159783432761038007155991378021604843783551977718968220735768757405859977 : Int) * 5950906914121885206175789061216736967989592969227111723707990489823089400616165282184697607833771705309563900322411933280286831934894460386995420214067200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogK : Rat) * L2.lo)) = N3.frac (85875453834110155878720388090512205777533462215861141688015840422585277365426452764450163236404692159783432761038007155991378021604843783551977718968220735768757405859977) (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((615948630654246603649594563837754515382750081273231899367727992907433299064874245827901858602835886758143707347915262980942026961405411512 : Int) * 25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 + (194154726533592623793089430535513270180569030719972257596939722439137833874736598014443478842717944881704466359384066433401028154326767701978553 : Int) * 6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125) * (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 : Int) = (108787554803268282222406107525374155469002138859208614285984616394146255879456741280635542944170397542871641945202724709418008214687175649734409298290065873272931 : Int) * 6738735826047159822149315243338071562019946426942348894251465065977667516244772484943777014290271986047840072826954787406965172640673828125 * 25761501792735433792968783814791069125496073459857626509558400388844542859810239316816872761185158897443999568495289754460116155562313681328984503091200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) = N3.frac (108787554803268282222406107525374155469002138859208614285984616394146255879456741280635542944170397542871641945202724709418008214687175649734409298290065873272931) (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1204747844889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((108787554803268282222406107525374155469002138859208614285984616394146255879456741280635542944170397542871641945202724709418008214687175649734409298290065873272931 : Int) * 1204747844889 + (1 : Int) * 1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000) * (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 : Int) = (108787554804256191342039382282146558170618993872945857783913642673509901485292195206988877439873238705114824633834889109349059873923307423485114383771025873272931 : Int) * 1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 * 1204747844889 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogUp - q11EdgeS003G035082P00LogDown) / q11EdgeS003G035082P00LogDown)) = N3.frac (108787554804256191342039382282146558170618993872945857783913642673509901485292195206988877439873238705114824633834889109349059873923307423485114383771025873272931) (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108787554804256191342039382282146558170618993872945857783913642673509901485292195206988877439873238705114824633834889109349059873923307423485114383771025873272931 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000) * (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 : Int) = (85875453834158394504790230337894021952609172768578431872083384465187381479320447075906140789217727502053672350828230796203661655708986117210074461060420611109240578129783 : Int) * 1190181382824377041235157812243347393597918593845422344741598097964617880123233056436939521566754341061912780064482386656057366386978892077399084042813440000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogUp - q11EdgeS003G035082P00LogDown) / q11EdgeS003G035082P00LogDown)) + ((q11EdgeS003G035082P00LogK : Rat) * L2.hi)) = N3.frac (85875453834158394504790230337894021952609172768578431872083384465187381479320447075906140789217727502053672350828230796203661655708986117210074461060420611109240578129783) (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1624746729653 : Int) * 58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 ≤ (85875453834110155878720388090512205777533462215861141688015840422585277365426452764450163236404692159783432761038007155991378021604843783551977718968220735768757405859977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3018944646405449370562708464216477419385547454455235524924571441838397089770360603734481515803927862018903527770473774648761570162393102709075192798842041958392399921152 rfl
  have hInt114 : (85875453834110155878720388090512205777533462215861141688015840422585277365426452764450163236404692159783432761038007155991378021604843783551977718968220735768757405859977 : Int) * 1099511627776 < ((1624746729653 : Int)+1) * 58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55095380686816085845997731586728219533637821385653277401911273185340210338121878480100456060697748947644806436315580261291539522951810612007676957729157958041607600078847 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogK : Rat) * L2.lo))) = N3.frac (1624746729653) 1099511627776 := root129_rdn_cert (1624746729653 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1624746729654 : Int)-1) * 58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 < (85875453834158394504790230337894021952609172768578431872083384465187381479320447075906140789217727502053672350828230796203661655708986117210074461060420611109240578129783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56057874918135488252877485304917187277393937678307246536935556392050180389216564262511978486772358513786208548654622498699086354967654642586216001157777014669012115652607 rfl
  have hInt118 : (85875453834158394504790230337894021952609172768578431872083384465187381479320447075906140789217727502053672350828230796203661655708986117210074461060420611109240578129783 : Int) * 1099511627776 ≤ (1624746729654 : Int) * 58114325333221535216560440050944696953023368840108512926835844627178607427892239083834937576501676809663709964086054035940301093114203714716752150528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2056450415086046963682954746027509675629431161801266389900288235128427038675674821322959089729318295877501415431431537241214738146549072130536149370222985330987884347392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogUp - q11EdgeS003G035082P00LogDown) / q11EdgeS003G035082P00LogDown)) + ((q11EdgeS003G035082P00LogK : Rat) * L2.hi))) = N3.frac (1624746729654) 1099511627776 := root129_rup_cert (1624746729654 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082P00LogPositive.lo = N3.frac (1624746729653) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G035082P00LogPositive.hi = N3.frac (812373364827) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1624746729653 : Int) * 1099511627776 = (1624746729653 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogK : Rat) * L2.lo))) = q11EdgeS003G035082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1624746729654 : Int) * 549755813888 = (812373364827 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P00LogY * q11EdgeS003G035082P00LogP6) / ((1 : Rat) - (q11EdgeS003G035082P00LogY ^ 2))))) + ((q11EdgeS003G035082P00LogUp - q11EdgeS003G035082P00LogDown) / q11EdgeS003G035082P00LogDown)) + ((q11EdgeS003G035082P00LogK : Rat) * L2.hi))) = q11EdgeS003G035082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082P00LogValue : QI := ⟨((1624746729653 : Rat) / 1099511627776), ((812373364827 : Rat) / 549755813888)⟩
theorem q11EdgeS003G035082P00LogValue_exact : logI q11EdgeS003G035082P00LogArgument = q11EdgeS003G035082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P00LogArgument q11EdgeS003G035082P00LogK q11EdgeS003G035082P00LogPositive q11EdgeS003G035082P00LogValue q11EdgeS003G035082P00LogK_exact q11EdgeS003G035082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P00LogArgument = N3.frac (120569955981436106126824491309520262175117201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (120569955981436106126824491309520262175117201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120569955981436106126824491309520262175117200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P00LogPositive.lo = N3.frac (1624746729653) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G035082P00LogPositive.hi = N3.frac (812373364827) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G035082P00LogValue.lo = N3.frac (1624746729653) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G035082P00LogValue.hi = N3.frac (812373364827) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1624746729653 : Int) * 1099511627776 = (1624746729653 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G035082P00LogPositive.lo = q11EdgeS003G035082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812373364827 : Int) * 549755813888 = (812373364827 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G035082P00LogPositive.hi = q11EdgeS003G035082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P00AtanMagnitude : Rat := ((3561323609873033807133 : Rat) / 844769744650000000000)
def q11EdgeS003G035082P00AtanReduced : Rat := ((844769744650000000000 : Rat) / 3561323609873033807133)
def q11EdgeS003G035082P00AtanRatio : Rat := ((-182244631273033807133 : Rat) / 15090064184142135228532)
def q11EdgeS003G035082P00AtanDown : Rat := ((-13278942273 : Rat) / 1099511627776)
def q11EdgeS003G035082P00AtanUp : Rat := ((-207483473 : Rat) / 17179869184)
def q11EdgeS003G035082P00AtanIndex : Nat := 1
theorem q11EdgeS003G035082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P00AtanArgument = q11EdgeS003G035082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P00AtanArgument = N3.frac (3561323609873033807133) (844769744650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (0 : Int) * 844769744650000000000 ≤ (3561323609873033807133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3561323609873033807133 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P00AtanMagnitude = N3.frac (3561323609873033807133) (844769744650000000000) := rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3561323609873033807133 : Int) * 844769744650000000000 = (3561323609873033807133 : Int) * 844769744650000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P00AtanArgument = q11EdgeS003G035082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P00AtanMagnitude = q11EdgeS003G035082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P00AtanMagnitude = N3.frac (3561323609873033807133) (844769744650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt5 : (1 : Int) * 844769744650000000000 < (3561323609873033807133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2716553865223033807132 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (844769744650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 844769744650000000000 * (3561323609873033807133 : Int) = (844769744650000000000 : Int) * 1 * (3561323609873033807133 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P00AtanMagnitude) = N3.frac (844769744650000000000) (3561323609873033807133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P00AtanReduced = N3.frac (844769744650000000000) (3561323609873033807133) := rfl
  have hInt14 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (844769744650000000000 : Int) * 3561323609873033807133 = (844769744650000000000 : Int) * 3561323609873033807133 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P00AtanMagnitude) = q11EdgeS003G035082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P00AtanIndex_exact : atIdx q11EdgeS003G035082P00AtanReduced = q11EdgeS003G035082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P00AtanReduced = N3.frac (844769744650000000000) (3561323609873033807133) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3561323609873033807133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3561323609873033807132 rfl
  have hInt12 : (1 : Int) * 3561323609873033807133 ≤ (844769744650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3196834347326966192867 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3561323609873033807133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3561323609873033807132 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (844769744650000000000 : Int) * 8 < (3 : Int) * 3561323609873033807133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3925812872419101421398 rfl
  have hBridge25 : q11EdgeS003G035082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082P00AtanIndex]
theorem q11EdgeS003G035082P00AtanRatio_exact : (q11EdgeS003G035082P00AtanReduced - (q11EdgeS003G035082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P00AtanReduced * ((q11EdgeS003G035082P00AtanIndex : Rat) / 4)) = q11EdgeS003G035082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P00AtanReduced = N3.frac (844769744650000000000) (3561323609873033807133) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14245294439492135228532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((844769744650000000000 : Int) * 4 - (1 : Int) * 3561323609873033807133) * (14245294439492135228532 : Int) = (-182244631273033807133 : Int) * 3561323609873033807133 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082P00AtanReduced - ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-182244631273033807133) (14245294439492135228532) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (844769744650000000000 : Int) * (1 : Int) * (3561323609873033807133 : Int) = (211192436162500000000 : Int) * 3561323609873033807133 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082P00AtanReduced * ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (211192436162500000000) (3561323609873033807133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3561323609873033807133 + (211192436162500000000 : Int) * 1) * (3561323609873033807133 : Int) = (3772516046035533807133 : Int) * 1 * 3561323609873033807133 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P00AtanReduced * ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3772516046035533807133) (3561323609873033807133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14245294439492135228532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3561323609873033807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15090064184142135228532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3772516046035533807133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-182244631273033807133 : Int) * 3561323609873033807133 * (15090064184142135228532 : Int) = (-182244631273033807133 : Int) * 14245294439492135228532 * (3772516046035533807133 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P00AtanReduced - ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P00AtanReduced * ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-182244631273033807133) (15090064184142135228532) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P00AtanRatio = N3.frac (-182244631273033807133) (15090064184142135228532) := rfl
  have hInt35 : (15090064184142135228532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15090064184142135228532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-182244631273033807133 : Int) * 15090064184142135228532 = (-182244631273033807133 : Int) * 15090064184142135228532 := rfl
  have hBridge38 : ((q11EdgeS003G035082P00AtanReduced - ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P00AtanReduced * ((q11EdgeS003G035082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P00AtanDown_exact : rdn q11EdgeS003G035082P00AtanRatio = q11EdgeS003G035082P00AtanDown := by
  have hBridge1 : q11EdgeS003G035082P00AtanRatio = N3.frac (-182244631273033807133) (15090064184142135228532) := rfl
  have hInt2 : 0 < (15090064184142135228532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-13278942273 : Int) * 15090064184142135228532 ≤ (-182244631273033807133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12637939351952820807028 rfl
  have hInt4 : (-182244631273033807133 : Int) * 1099511627776 < ((-13278942273 : Int)+1) * 15090064184142135228532 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2452124832189314421503 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P00AtanRatio) = N3.frac (-13278942273) 1099511627776 := root129_rdn_cert (-13278942273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-13278942273 : Int) * 1099511627776 = (-13278942273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P00AtanRatio) = q11EdgeS003G035082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P00AtanUp_exact : rup q11EdgeS003G035082P00AtanRatio = q11EdgeS003G035082P00AtanUp := by
  have hBridge1 : q11EdgeS003G035082P00AtanRatio = N3.frac (-182244631273033807133) (15090064184142135228532) := rfl
  have hInt2 : 0 < (15090064184142135228532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-13278942272 : Int)-1) * 15090064184142135228532 < (-182244631273033807133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12637939351952820807027 rfl
  have hInt4 : (-182244631273033807133 : Int) * 1099511627776 ≤ (-13278942272 : Int) * 15090064184142135228532 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2452124832189314421504 rfl
  have hBridge5 : (rup q11EdgeS003G035082P00AtanRatio) = N3.frac (-13278942272) 1099511627776 := root129_rup_cert (-13278942272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P00AtanUp = N3.frac (-207483473) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-13278942272 : Int) * 17179869184 = (-207483473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P00AtanRatio) = q11EdgeS003G035082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P00AtanH0 : Rat := ((994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G035082P00AtanH1 : Rat := ((822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G035082P00AtanH2 : Rat := ((136033051708837933436459738949425621938219714849306865568425837375087416157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G035082P00AtanH3 : Rat := ((16074694438267340247350188830205686583817691125511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G035082P00AtanH4 : Rat := ((13296597042989913924109175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P00AtanP1 : Rat := ((176330307889666406529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P00AtanP2 : Rat := ((31092377480464550973197063712223893827841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P00AtanP3 : Rat := ((5482528494152044519209086977768780318827105270094325044373889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P00AtanP4 : Rat := ((966735937387699138834904742342849133348901048691179923720252601257729295346721281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P00AtanP5 : Rat := ((170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P00AtanP6 : Rat := ((30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P00AtanH6_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 6 0 = q11EdgeS003G035082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P00AtanH5_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 5 1 = q11EdgeS003G035082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-176330307889666406529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH6)) = q11EdgeS003G035082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P00AtanDown ^ 2) 5 0 q11EdgeS003G035082P00AtanH6 q11EdgeS003G035082P00AtanH5 q11EdgeS003G035082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0a56f0573c1d492 : q11EdgeS003G035082P00AtanH4 = N3.frac (13296597042989913924109175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanH4_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 4 2 = q11EdgeS003G035082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH4 = N3.frac (13296597042989913924109175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c0a56f0573c1d492
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-176330307889666406529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-176330307889666406529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH5) = N3.frac (-176330307889666406529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-176330307889666406529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296597042989913924109175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH5)) = N3.frac (13296597042989913924109175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296597042989913924109175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296597042989913924109175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH5)) = q11EdgeS003G035082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P00AtanDown ^ 2) 4 1 q11EdgeS003G035082P00AtanH5 q11EdgeS003G035082P00AtanH4 q11EdgeS003G035082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_acbf60c61f404e1c : q11EdgeS003G035082P00AtanH3 = N3.frac (16074694438267340247350188830205686583817691125511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanH3_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 3 3 = q11EdgeS003G035082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH3 = N3.frac (16074694438267340247350188830205686583817691125511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acbf60c61f404e1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P00AtanH4 = N3.frac (13296597042989913924109175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c0a56f0573c1d492
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-176330307889666406529 : Int) * (13296597042989913924109175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-260510338941693270049189953346661771080978175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH4) = N3.frac (-260510338941693270049189953346661771080978175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-260510338941693270049189953346661771080978175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074694438267340247350188830205686583817691125511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH4)) = N3.frac (16074694438267340247350188830205686583817691125511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074694438267340247350188830205686583817691125511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074694438267340247350188830205686583817691125511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH4)) = q11EdgeS003G035082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P00AtanDown ^ 2) 3 2 q11EdgeS003G035082P00AtanH4 q11EdgeS003G035082P00AtanH3 q11EdgeS003G035082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c4394dff9c5cabd5 : q11EdgeS003G035082P00AtanH2 = N3.frac (136033051708837933436459738949425621938219714849306865568425837375087416157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanH2_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 2 4 = q11EdgeS003G035082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH2 = N3.frac (136033051708837933436459738949425621938219714849306865568425837375087416157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4394dff9c5cabd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P00AtanH3 = N3.frac (16074694438267340247350188830205686583817691125511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acbf60c61f404e1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-176330307889666406529 : Int) * (16074694438267340247350188830205686583817691125511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2834455819531988290833721555820756099309042023158841387568024888861319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH3) = N3.frac (-2834455819531988290833721555820756099309042023158841387568024888861319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2834455819531988290833721555820756099309042023158841387568024888861319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136033051708837933436459738949425621938219714849306865568425837375087416157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH3)) = N3.frac (136033051708837933436459738949425621938219714849306865568425837375087416157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136033051708837933436459738949425621938219714849306865568425837375087416157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136033051708837933436459738949425621938219714849306865568425837375087416157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH3)) = q11EdgeS003G035082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P00AtanDown ^ 2) 2 3 q11EdgeS003G035082P00AtanH3 q11EdgeS003G035082P00AtanH2 q11EdgeS003G035082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1721b1a3220f06e3 : q11EdgeS003G035082P00AtanH1 = N3.frac (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanH1_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 1 5 = q11EdgeS003G035082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH1 = N3.frac (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1721b1a3220f06e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P00AtanH2 = N3.frac (136033051708837933436459738949425621938219714849306865568425837375087416157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c4394dff9c5cabd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-176330307889666406529 : Int) * (136033051708837933436459738949425621938219714849306865568425837375087416157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-23986749890990303699071997792949709492753128091167580096534157247751131943532333638645764889053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH2) = N3.frac (-23986749890990303699071997792949709492753128091167580096534157247751131943532333638645764889053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-23986749890990303699071997792949709492753128091167580096534157247751131943532333638645764889053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH2)) = N3.frac (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH2)) = q11EdgeS003G035082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P00AtanDown ^ 2) 1 4 q11EdgeS003G035082P00AtanH2 q11EdgeS003G035082P00AtanH1 q11EdgeS003G035082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf10d796e965b35d : q11EdgeS003G035082P00AtanH0 = N3.frac (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanH0_exact : hsum (-q11EdgeS003G035082P00AtanDown ^ 2) 0 6 = q11EdgeS003G035082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge8 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (-176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P00AtanH0 = N3.frac (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf10d796e965b35d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P00AtanH1 = N3.frac (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1721b1a3220f06e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-176330307889666406529 : Int) * (822283048579877410810986140881898714993562981723037813689321416539811341029716014757924466175914601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-48331141042847767616812325963333728916980210780641519325406801479567666719768487348863112419551843083083018813884276643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH1) = N3.frac (-48331141042847767616812325963333728916980210780641519325406801479567666719768487348863112419551843083083018813884276643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-48331141042847767616812325963333728916980210780641519325406801479567666719768487348863112419551843083083018813884276643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH1)) = N3.frac (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P00AtanDown ^ 2)) * q11EdgeS003G035082P00AtanH1)) = q11EdgeS003G035082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P00AtanDown ^ 2) 0 5 q11EdgeS003G035082P00AtanH1 q11EdgeS003G035082P00AtanH0 q11EdgeS003G035082P00AtanH1_exact hBridge33
theorem q11EdgeS003G035082P00AtanP0_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cfaa7038d8e1193f : q11EdgeS003G035082P00AtanP1 = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanP1_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP1 = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfaa7038d8e1193f
  have hBridge2 : q11EdgeS003G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge10 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (176330307889666406529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00AtanP0 * (q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176330307889666406529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (176330307889666406529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P00AtanP0 * (q11EdgeS003G035082P00AtanDown ^ 2)) = q11EdgeS003G035082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00AtanDown ^ 2) 0 q11EdgeS003G035082P00AtanP0 q11EdgeS003G035082P00AtanP1 q11EdgeS003G035082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19f564e5f91aeddc : q11EdgeS003G035082P00AtanP2 = N3.frac (31092377480464550973197063712223893827841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanP2_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP2 = N3.frac (31092377480464550973197063712223893827841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19f564e5f91aeddc
  have hBridge2 : q11EdgeS003G035082P00AtanP1 = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfaa7038d8e1193f
  have hBridge3 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge10 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176330307889666406529 : Int) * (176330307889666406529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31092377480464550973197063712223893827841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00AtanP1 * (q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (31092377480464550973197063712223893827841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31092377480464550973197063712223893827841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31092377480464550973197063712223893827841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P00AtanP1 * (q11EdgeS003G035082P00AtanDown ^ 2)) = q11EdgeS003G035082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00AtanDown ^ 2) 1 q11EdgeS003G035082P00AtanP1 q11EdgeS003G035082P00AtanP2 q11EdgeS003G035082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_597c46e97bbf3b60 : q11EdgeS003G035082P00AtanP3 = N3.frac (5482528494152044519209086977768780318827105270094325044373889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanP3_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP3 = N3.frac (5482528494152044519209086977768780318827105270094325044373889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_597c46e97bbf3b60
  have hBridge2 : q11EdgeS003G035082P00AtanP2 = N3.frac (31092377480464550973197063712223893827841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19f564e5f91aeddc
  have hBridge3 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge10 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31092377480464550973197063712223893827841 : Int) * (176330307889666406529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5482528494152044519209086977768780318827105270094325044373889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00AtanP2 * (q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (5482528494152044519209086977768780318827105270094325044373889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5482528494152044519209086977768780318827105270094325044373889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5482528494152044519209086977768780318827105270094325044373889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P00AtanP2 * (q11EdgeS003G035082P00AtanDown ^ 2)) = q11EdgeS003G035082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00AtanDown ^ 2) 2 q11EdgeS003G035082P00AtanP2 q11EdgeS003G035082P00AtanP3 q11EdgeS003G035082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ca9041d17d53b0e : q11EdgeS003G035082P00AtanP4 = N3.frac (966735937387699138834904742342849133348901048691179923720252601257729295346721281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanP4_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP4 = N3.frac (966735937387699138834904742342849133348901048691179923720252601257729295346721281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ca9041d17d53b0e
  have hBridge2 : q11EdgeS003G035082P00AtanP3 = N3.frac (5482528494152044519209086977768780318827105270094325044373889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_597c46e97bbf3b60
  have hBridge3 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge10 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5482528494152044519209086977768780318827105270094325044373889 : Int) * (176330307889666406529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (966735937387699138834904742342849133348901048691179923720252601257729295346721281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00AtanP3 * (q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (966735937387699138834904742342849133348901048691179923720252601257729295346721281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (966735937387699138834904742342849133348901048691179923720252601257729295346721281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (966735937387699138834904742342849133348901048691179923720252601257729295346721281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P00AtanP3 * (q11EdgeS003G035082P00AtanDown ^ 2)) = q11EdgeS003G035082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00AtanDown ^ 2) 3 q11EdgeS003G035082P00AtanP3 q11EdgeS003G035082P00AtanP4 q11EdgeS003G035082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4f3ae1dbebc999c9 : q11EdgeS003G035082P00AtanP5 = N3.frac (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanP5_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP5 = N3.frac (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f3ae1dbebc999c9
  have hBridge2 : q11EdgeS003G035082P00AtanP4 = N3.frac (966735937387699138834904742342849133348901048691179923720252601257729295346721281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ca9041d17d53b0e
  have hBridge3 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge10 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (966735937387699138834904742342849133348901048691179923720252601257729295346721281 : Int) * (176330307889666406529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00AtanP4 * (q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P00AtanP4 * (q11EdgeS003G035082P00AtanDown ^ 2)) = q11EdgeS003G035082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00AtanDown ^ 2) 4 q11EdgeS003G035082P00AtanP4 q11EdgeS003G035082P00AtanP5 q11EdgeS003G035082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa0e8d46e6e06b67 : q11EdgeS003G035082P00AtanP6 = N3.frac (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanP6_exact : (q11EdgeS003G035082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P00AtanP6 = N3.frac (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa0e8d46e6e06b67
  have hBridge2 : q11EdgeS003G035082P00AtanP5 = N3.frac (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f3ae1dbebc999c9
  have hBridge3 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13278942273 : Int) * (-13278942273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176330307889666406529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P00AtanDown ^ 2) = (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanDown) := pow_two q11EdgeS003G035082P00AtanDown
  have hBridge10 : (q11EdgeS003G035082P00AtanDown ^ 2) = N3.frac (176330307889666406529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170464845487578254652553007867708060854278876994436435722110424690509453592509762899532110189401643649 : Int) * (176330307889666406529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P00AtanP5 * (q11EdgeS003G035082P00AtanDown ^ 2)) = N3.frac (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P00AtanP5 * (q11EdgeS003G035082P00AtanDown ^ 2)) = q11EdgeS003G035082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P00AtanDown ^ 2) 5 q11EdgeS003G035082P00AtanP5 q11EdgeS003G035082P00AtanP6 q11EdgeS003G035082P00AtanP5_exact hBridge19
def q11EdgeS003G035082P00AtanSeries : QI := ⟨((-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713 : Rat) / (5005 * 2 ^ 520)), ((-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G035082P00AtanShifted : QI := ⟨((381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711 : Rat) / (477313995361328125 * 2 ^ 520)), ((381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G035082P00AtanPositive : QI := ⟨((2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G035082P00AtanValue : QI := ⟨((1471030234233 : Rat) / 1099511627776), ((1471030234235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_671542d18f1f4190 : q11EdgeS003G035082P00AtanSeries.lo = N3.frac (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b40e4b45a65e37d : q11EdgeS003G035082P00AtanSeries.hi = N3.frac (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanSeries_exact : atser q11EdgeS003G035082P00AtanRatio = q11EdgeS003G035082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P00AtanRatio q11EdgeS003G035082P00AtanDown q11EdgeS003G035082P00AtanUp q11EdgeS003G035082P00AtanH0 q11EdgeS003G035082P00AtanP6 q11EdgeS003G035082P00AtanSeries
    q11EdgeS003G035082P00AtanDown_exact q11EdgeS003G035082P00AtanUp_exact q11EdgeS003G035082P00AtanH0_exact q11EdgeS003G035082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P00AtanDown = N3.frac (-13278942273) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P00AtanUp = N3.frac (-207483473) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G035082P00AtanH0 = N3.frac (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf10d796e965b35d
  have hBridge7 : q11EdgeS003G035082P00AtanP6 = N3.frac (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa0e8d46e6e06b67
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13278942273 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13278942272 rfl
  have hBridge11 : q11EdgeS003G035082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-13278942273 : Int) * (994117871922416959249912068895196237888019750028470410920478445466669766809764091445064597900433513259739638190693900673117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-13200833833815382336515775743185309729921789698911948693101622070892686379021228743047305946275813624250662710544130472851516485974941 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanH0) = N3.frac (-13200833833815382336515775743185309729921789698911948693101622070892686379021228743047305946275813624250662710544130472851516485974941) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G035082P00AtanDown) = N3.frac (13278942273) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13278942273) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13278942273 : Int) * (30058118689189084853863816934504887702163771763517356412135369567974782704905121940523157375231556098586196128892024984321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) = N3.frac (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) / (13 : Rat)) = N3.frac (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-13200833833815382336515775743185309729921789698911948693101622070892686379021228743047305946275813624250662710544130472851516485974941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanH0) - (((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) / (13 : Rat))) = N3.frac (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-13200833833815382336515775743185309729921789698911948693101622070892686379021228743047305946275813624250662710544130472851516485974941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (399140022908724286956156266076730225633380342439694383230311969154658089058153908190232746205394033441087195310213267216872289101633 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-207464775207843251678863006405248230541705948802898228857939009931313139735256180636440910929168415055351583946267110185741811926676349354455138512040157034303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanH0) + (((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) / (13 : Rat))) = N3.frac (-207464775207843251678863006405248230541705948802898228857939009931313139735256180636440910929168415055351583946267110185741811926676349354455138512040157034303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-207483473 : Int) * 1099511627776 - (-13278942273 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G035082P00AtanUp - q11EdgeS003G035082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-207464775207843251678863006405248230541705948802898228857939009931313139735256180636440910929168415055351583946267110185741811926676349354455138512040157034303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanH0) + (((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P00AtanUp - q11EdgeS003G035082P00AtanDown)) = N3.frac (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G035082P00AtanSeries.lo = N3.frac (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_671542d18f1f4190
  have hBridge53 : q11EdgeS003G035082P00AtanSeries.hi = N3.frac (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b40e4b45a65e37d
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanH0) - (((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) / (13 : Rat))) = q11EdgeS003G035082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G035082P00AtanDown * q11EdgeS003G035082P00AtanH0) + (((-q11EdgeS003G035082P00AtanDown) * q11EdgeS003G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P00AtanUp - q11EdgeS003G035082P00AtanDown)) = q11EdgeS003G035082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a93642c21c8ff10f : q11EdgeS003G035082P00AtanShifted.lo = N3.frac (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af06be101289f909 : q11EdgeS003G035082P00AtanShifted.hi = N3.frac (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanShifted_exact : atanS q11EdgeS003G035082P00AtanReduced = q11EdgeS003G035082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P00AtanReduced q11EdgeS003G035082P00AtanRatio q11EdgeS003G035082P00AtanIndex q11EdgeS003G035082P00AtanSeries q11EdgeS003G035082P00AtanShifted
    q11EdgeS003G035082P00AtanIndex_exact q11EdgeS003G035082P00AtanRatio_exact q11EdgeS003G035082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P00AtanSeries.lo = N3.frac (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_671542d18f1f4190
  have hBridge9 : q11EdgeS003G035082P00AtanSeries.hi = N3.frac (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b40e4b45a65e37d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-207464775207843251678863313743065870259406905043223107940212747634176818299931267976657160015896989833860890425481688339147561563816738218670895503702765291713 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082P00AtanSeries.lo) = N3.frac (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-207464775192218900184531465287183336406591151442626495153900829321263059152331195083647984000466283009518806630612176395479171779084632236180300644082174703423 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082P00AtanSeries.hi) = N3.frac (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P00AtanShifted.lo = N3.frac (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93642c21c8ff10f
  have hBridge21 : q11EdgeS003G035082P00AtanShifted.hi = N3.frac (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af06be101289f909
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082P00AtanSeries.lo) = q11EdgeS003G035082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082P00AtanSeries.hi) = q11EdgeS003G035082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0994b0be5053df16 : q11EdgeS003G035082P00AtanPositive.lo = N3.frac (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b67a779b646379a : q11EdgeS003G035082P00AtanPositive.hi = N3.frac (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P00AtanPositive_exact : atanP q11EdgeS003G035082P00AtanMagnitude = q11EdgeS003G035082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P00AtanMagnitude q11EdgeS003G035082P00AtanReduced q11EdgeS003G035082P00AtanShifted q11EdgeS003G035082P00AtanPositive
    q11EdgeS003G035082P00AtanReduced_exact q11EdgeS003G035082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P00AtanMagnitude = N3.frac (3561323609873033807133) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (1 : Int) * 844769744650000000000 < (3561323609873033807133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2716553865223033807132 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P00AtanShifted.lo = N3.frac (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93642c21c8ff10f
  have hBridge24 : q11EdgeS003G035082P00AtanShifted.hi = N3.frac (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af06be101289f909
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (381571000168740650159708944785981116765659367357428571447055494646095426426644051438272502856486165443631485921079470844363140489974567810321285960390362753861852633248580337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P00AtanShifted.hi) = N3.frac (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (381571000167250595883367491162701904245412845684226153516572111277590806568701531057657953253182639960956363202613657017675350780573774002627195078131072784363033948518333711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P00AtanShifted.lo) = N3.frac (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P00AtanPositive.lo = N3.frac (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0994b0be5053df16
  have hBridge46 : q11EdgeS003G035082P00AtanPositive.hi = N3.frac (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b67a779b646379a
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P00AtanShifted.hi) = q11EdgeS003G035082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P00AtanShifted.lo) = q11EdgeS003G035082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P00AtanValue_exact : atanI q11EdgeS003G035082P00AtanArgument = q11EdgeS003G035082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P00AtanArgument q11EdgeS003G035082P00AtanMagnitude q11EdgeS003G035082P00AtanPositive q11EdgeS003G035082P00AtanValue
    q11EdgeS003G035082P00AtanMagnitude_exact q11EdgeS003G035082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P00AtanArgument = N3.frac (3561323609873033807133) (844769744650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (844769744650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844769744649999999999 rfl
  have hInt7 : (0 : Int) * 844769744650000000000 ≤ (3561323609873033807133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3561323609873033807133 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P00AtanPositive.lo = N3.frac (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0994b0be5053df16
  have hBridge10 : q11EdgeS003G035082P00AtanPositive.hi = N3.frac (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b67a779b646379a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1471030234233 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 586271961190453913863487089290853332617167059033410724284045619756129246436981788677007200820462500527313435015855670273790155979955761705448947694154321430328577462766665728 rfl
  have hInt13 : (2191914886326870119837287569421285378448722056412785490540475874984195368482767243296017046887945762499332605856459761867884550116662331679356910926122408817636471781434309903 : Int) * 1099511627776 < ((1471030234233 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1052060038061565092078114353971360043067262285011143202852341709975985718663557826042069480388652530126705350389988145266323080921259877517741980364328366569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P00AtanPositive.lo) = N3.frac (1471030234233) 1099511627776 := root129_rdn_cert (1471030234233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1471030234235 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 586271973800041723915104849495030451024927053930824486012456020474201403638899520019603606445687190614189279614212731748834560199674050134749482474702203779257458715938258943 rfl
  have hInt17 : (2191914886328360174121820683040824685998676585302298975349381405072922757976391700325292171316751986055603111980971150847842433753092344564751567992887776983251245106456969969 : Int) * 1099511627776 ≤ (1471030234235 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1052060025451977282026496593767182924659502290113729441123931309257913561461640094699473074763427840039829505791631083791278676701541589088441445583780484220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G035082P00AtanPositive.hi) = N3.frac (1471030234235) 1099511627776 := root129_rup_cert (1471030234235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P00AtanValue.lo = N3.frac (1471030234233) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082P00AtanValue.hi = N3.frac (1471030234235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1471030234233 : Int) * 1099511627776 = (1471030234233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P00AtanPositive.lo) = q11EdgeS003G035082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1471030234235 : Int) * 1099511627776 = (1471030234235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P00AtanPositive.hi) = q11EdgeS003G035082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P00 : EV := ⟨⟨((15735817879 : Rat) / 137438953472), ((125886543035 : Rat) / 1099511627776)⟩, ⟨((1624746729653 : Rat) / 2199023255552), ((812373364827 : Rat) / 1099511627776)⟩, ⟨((1471030234233 : Rat) / 1099511627776), ((1471030234235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082P00AtU_exact : edge q11EdgeS003G035082P00U q11EdgeS003G035082Y = q11EdgeS003G035082P00 := by
  refine q11Edge082_exact q11EdgeS003G035082P00U q11EdgeS003G035082Y q11EdgeS003G035082P00LogArgument q11EdgeS003G035082P00AtanArgument q11EdgeS003G035082P00LogValue q11EdgeS003G035082P00AtanValue q11EdgeS003G035082P00
    q11EdgeS003G035082P00LogArgument_exact q11EdgeS003G035082P00AtanArgument_exact q11EdgeS003G035082P00LogValue_exact q11EdgeS003G035082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P00U = N3.frac (10683970829619101421399) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (10683970829619101421399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10683970829619101421399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P00LogValue.lo = N3.frac (1624746729653) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G035082P00LogValue.hi = N3.frac (812373364827) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1624746729653 : Int) * (2199023255552 : Int) = (1624746729653 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) = N3.frac (1624746729653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (812373364827 : Int) * (1099511627776 : Int) = (812373364827 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) = N3.frac (812373364827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P00AtanValue.lo = N3.frac (1471030234233) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082P00AtanValue.hi = N3.frac (1471030234235) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1624746729653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-574276525899 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) - (1 : Rat)) = N3.frac (-574276525899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10683970829619101421399 : Int) * (-574276525899 : Int) * (11533768015366360030460520693760000 : Int) = (-6135553650839914413731150536312701 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) - (1 : Rat))) = N3.frac (-6135553650839914413731150536312701) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1471030234233 : Int) * (9010756262004968773797281792 : Int) = (5825071103181755149703671875 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.lo) = N3.frac (5825071103181755149703671875) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11533768015366360030460520693760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6135553650839914413731150536312701 : Int) * 9010756262004968773797281792 + (5825071103181755149703671875 : Int) * 11533768015366360030460520693760000) * (11533768015366360030460520693760000 : Int) = (1320537361232732177889549463687299 : Int) * 11533768015366360030460520693760000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.lo)) = N3.frac (1320537361232732177889549463687299) (11533768015366360030460520693760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((812373364827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-287138262949 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) - (1 : Rat)) = N3.frac (-287138262949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10683970829619101421399 : Int) * (-287138262949 : Int) * (5766884007683180015230260346880000 : Int) = (-3067776825414615221450765717445651 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) - (1 : Rat))) = N3.frac (-3067776825414615221450765717445651) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1471030234235 : Int) * (9010756262004968773797281792 : Int) = (5825071103189674866059765625 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.hi) = N3.frac (5825071103189674866059765625) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3067776825414615221450765717445651 : Int) * 9010756262004968773797281792 + (5825071103189674866059765625 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (660268680626776692827484282554349 : Int) * 5766884007683180015230260346880000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.hi)) = N3.frac (660268680626776692827484282554349) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11533768015366360030460520693760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (125886543032 : Int) * 11533768015366360030460520693760000 ≤ (1320537361232732177889549463687299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502555663418958065945192666497024 rfl
  have hInt80 : (1320537361232732177889549463687299 : Int) * 1099511627776 < ((125886543032 : Int)+1) * 11533768015366360030460520693760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11031212351947401964515328027262975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.lo))) = N3.frac (125886543032) 1099511627776 := root129_rdn_cert (125886543032 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((125886543035 : Int)-1) * 5766884007683180015230260346880000 < (660268680626776692827484282554349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164089837552242885854900544077823 rfl
  have hInt84 : (660268680626776692827484282554349 : Int) * 1099511627776 ≤ (125886543035 : Int) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5602794170130937129375359802802176 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.hi))) = N3.frac (125886543035) 1099511627776 := root129_rup_cert (125886543035 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P00.g.lo = N3.frac (15735817879) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (125886543032 : Int) * 137438953472 = (15735817879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.lo))) = q11EdgeS003G035082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P00.g.hi = N3.frac (125886543035) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (125886543035 : Int) * 1099511627776 = (125886543035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P00AtanValue.hi))) = q11EdgeS003G035082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P00.l.lo = N3.frac (1624746729653) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1624746729653 : Int) * 2199023255552 = (1624746729653 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.lo) = q11EdgeS003G035082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P00.l.hi = N3.frac (812373364827) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (812373364827 : Int) * 1099511627776 = (812373364827 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P00LogValue.hi) = q11EdgeS003G035082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P00.a.lo = N3.frac (1471030234233) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1471030234233 : Int) * 1099511627776 = (1471030234233 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082P00AtanValue.lo = q11EdgeS003G035082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P00.a.hi = N3.frac (1471030234235) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1471030234235 : Int) * 1099511627776 = (1471030234235 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082P00AtanValue.hi = q11EdgeS003G035082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P00_exact : edge (q11EdgeS003G035082X - pinnedEdge 0) q11EdgeS003G035082Y = q11EdgeS003G035082P00 := by
  rw [q11EdgeS003G035082P00U_exact]
  exact q11EdgeS003G035082P00AtU_exact

end Li2Lean.P0.Q11Data
end
