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
def q11EdgeS003G035082P01U : Rat := ((5014176011639120522887 : Rat) / 2622475225363441502500)
def q11EdgeS003G035082P01LogArgument : Rat := ((26747641899018256667554643770289352290814769 : Rat) / 6877376307645033297218140850739457506250000)
def q11EdgeS003G035082P01AtanArgument : Rat := ((5014176011639120522887 : Rat) / 1267154616975000000000)
theorem q11EdgeS003G035082P01U_exact : q11EdgeS003G035082X - pinnedEdge 1 = q11EdgeS003G035082P01U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (12 : Int) * 5244950450726883005000) * (2622475225363441502500 : Int) = (5014176011639120522887 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 1) = N3.frac (5014176011639120522887) (2622475225363441502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P01U = N3.frac (5014176011639120522887) (2622475225363441502500) := rfl
  have hInt9 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5014176011639120522887 : Int) * 2622475225363441502500 = (5014176011639120522887 : Int) * 2622475225363441502500 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 1) = q11EdgeS003G035082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P01LogArgument_exact : q11EdgeS003G035082P01U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P01LogArgument := by
  have hBridge1 : q11EdgeS003G035082P01U = N3.frac (5014176011639120522887) (2622475225363441502500) := rfl
  have hInt2 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5014176011639120522887 : Int) * (5014176011639120522887 : Int) * (6877376307645033297218140850739457506250000 : Int) = (25141961075697197709404018770289352290814769 : Int) * 2622475225363441502500 * 2622475225363441502500 := rfl
  have hBridge6 : (q11EdgeS003G035082P01U * q11EdgeS003G035082P01U) = N3.frac (25141961075697197709404018770289352290814769) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01U ^ 2) = (q11EdgeS003G035082P01U * q11EdgeS003G035082P01U) := pow_two q11EdgeS003G035082P01U
  have hBridge8 : (q11EdgeS003G035082P01U ^ 2) = N3.frac (25141961075697197709404018770289352290814769) (6877376307645033297218140850739457506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25141961075697197709404018770289352290814769 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 6877376307645033297218140850739457506250000) * (6877376307645033297218140850739457506250000 : Int) = (26747641899018256667554643770289352290814769 : Int) * 6877376307645033297218140850739457506250000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P01U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (26747641899018256667554643770289352290814769) (6877376307645033297218140850739457506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P01LogArgument = N3.frac (26747641899018256667554643770289352290814769) (6877376307645033297218140850739457506250000) := rfl
  have hInt23 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26747641899018256667554643770289352290814769 : Int) * 6877376307645033297218140850739457506250000 = (26747641899018256667554643770289352290814769 : Int) * 6877376307645033297218140850739457506250000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P01U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P01AtanArgument_exact : q11EdgeS003G035082P01U / q11EdgeS003G035082Y = q11EdgeS003G035082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P01U = N3.frac (5014176011639120522887) (2622475225363441502500) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267154616975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5014176011639120522887 : Int) * 1048990090145376601 * (1267154616975000000000 : Int) = (5014176011639120522887 : Int) * 2622475225363441502500 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P01U / q11EdgeS003G035082Y) = N3.frac (5014176011639120522887) (1267154616975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P01AtanArgument = N3.frac (5014176011639120522887) (1267154616975000000000) := rfl
  have hInt10 : (1267154616975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1267154616975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5014176011639120522887 : Int) * 1267154616975000000000 = (5014176011639120522887 : Int) * 1267154616975000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P01U / q11EdgeS003G035082Y) = q11EdgeS003G035082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P01LogK : Int := 2
def q11EdgeS003G035082P01LogDown : Rat := ((267265287371 : Rat) / 274877906944)
def q11EdgeS003G035082P01LogUp : Rat := ((1069061149485 : Rat) / 1099511627776)
def q11EdgeS003G035082P01LogY : Rat := ((-7612619573 : Rat) / 542143194315)
theorem q11EdgeS003G035082P01LogK_exact : logRed q11EdgeS003G035082P01LogArgument = q11EdgeS003G035082P01LogK := by
  have hBridge1 : q11EdgeS003G035082P01LogArgument = N3.frac (26747641899018256667554643770289352290814769) (6877376307645033297218140850739457506250000) := rfl
  have hInt2 : (6877376307645033297218140850739457506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1875791307657709990296972256344564969910671 : Int) * 26747641899018256667554643770289352290814769 + (7295368455954093165429967510499794365643318 : Int) * 6877376307645033297218140850739457506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P01LogArgument.num = (26747641899018256667554643770289352290814769 : Int) ∧ q11EdgeS003G035082P01LogArgument.den = (6877376307645033297218140850739457506250000 : Nat) := N3.canonical hInt2 (-1875791307657709990296972256344564969910671) (7295368455954093165429967510499794365643318) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26747641899018256667554643770289352290814769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26747641899018256667554643770289352290814769 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26747641899018256667554643770289352290814769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6877376307645033297218140850739457506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6877376307645033297218140850739457506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6877376307645033297218140850739457506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26747641899018256667554643770289352290814769 : Int) * 1 * (27509505230580133188872563402957830025000000 : Int) = (26747641899018256667554643770289352290814769 : Int) * 6877376307645033297218140850739457506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P01LogArgument / pow2z (2 : Int)) = N3.frac (26747641899018256667554643770289352290814769) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26747641899018256667554643770289352290814769 : Int) * 3 ≤ (4 : Int) * 27509505230580133188872563402957830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29795095225265762752826322300963263227555693 rfl
  have hBridge42 : (q11EdgeS003G035082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt45 : (2 : Int) * 27509505230580133188872563402957830025000000 ≤ (26747641899018256667554643770289352290814769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25223915235894503624918804504952396822444307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26747641899018256667554643770289352290814769 : Int) - (Nat.log2 6877376307645033297218140850739457506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G035082P01LogDown_exact : rdn (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK) = q11EdgeS003G035082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogArgument = N3.frac (26747641899018256667554643770289352290814769) (6877376307645033297218140850739457506250000) := rfl
  have hInt10 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26747641899018256667554643770289352290814769 : Int) * 1 * (27509505230580133188872563402957830025000000 : Int) = (26747641899018256667554643770289352290814769 : Int) * 6877376307645033297218140850739457506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK) = N3.frac (26747641899018256667554643770289352290814769) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27509505230580133188872563402957830025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1069061149484 : Int) * 27509505230580133188872563402957830025000000 ≤ (26747641899018256667554643770289352290814769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18995549814850547742895111689672739391423744 rfl
  have hInt18 : (26747641899018256667554643770289352290814769 : Int) * 1099511627776 < ((1069061149484 : Int)+1) * 27509505230580133188872563402957830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8513955415729585445977451713285090633576255 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK)) = N3.frac (1069061149484) 1099511627776 := root129_rdn_cert (1069061149484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P01LogDown = N3.frac (267265287371) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069061149484 : Int) * 274877906944 = (267265287371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK)) = q11EdgeS003G035082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P01LogUp_exact : rup (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK) = q11EdgeS003G035082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogArgument = N3.frac (26747641899018256667554643770289352290814769) (6877376307645033297218140850739457506250000) := rfl
  have hInt10 : (6877376307645033297218140850739457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26747641899018256667554643770289352290814769 : Int) * 1 * (27509505230580133188872563402957830025000000 : Int) = (26747641899018256667554643770289352290814769 : Int) * 6877376307645033297218140850739457506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK) = N3.frac (26747641899018256667554643770289352290814769) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27509505230580133188872563402957830025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1069061149485 : Int)-1) * 27509505230580133188872563402957830025000000 < (26747641899018256667554643770289352290814769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18995549814850547742895111689672739391423743 rfl
  have hInt18 : (26747641899018256667554643770289352290814769 : Int) * 1099511627776 ≤ (1069061149485 : Int) * 27509505230580133188872563402957830025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8513955415729585445977451713285090633576256 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK)) = N3.frac (1069061149485) 1099511627776 := root129_rup_cert (1069061149485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P01LogUp = N3.frac (1069061149485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069061149485 : Int) * 1099511627776 = (1069061149485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P01LogArgument / pow2z q11EdgeS003G035082P01LogK)) = q11EdgeS003G035082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P01LogY_exact : logCoordinate q11EdgeS003G035082P01LogDown = q11EdgeS003G035082P01LogY := by
  have hBridge1 : q11EdgeS003G035082P01LogDown = N3.frac (267265287371) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((267265287371 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-7612619573 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P01LogDown - (1 : Rat)) = N3.frac (-7612619573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((267265287371 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (542143194315 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P01LogDown + (1 : Rat)) = N3.frac (542143194315) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7612619573 : Int) * 274877906944 * (542143194315 : Int) = (-7612619573 : Int) * 274877906944 * (542143194315 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P01LogDown - (1 : Rat)) / (q11EdgeS003G035082P01LogDown + (1 : Rat))) = N3.frac (-7612619573) (542143194315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P01LogDown = ((q11EdgeS003G035082P01LogDown - (1 : Rat)) / (q11EdgeS003G035082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P01LogDown = N3.frac (-7612619573) (542143194315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt23 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7612619573 : Int) * 542143194315 = (-7612619573 : Int) * 542143194315 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P01LogDown = q11EdgeS003G035082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P01LogH0 : Rat := ((56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156 : Rat) / 56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375)
def q11EdgeS003G035082P01LogH1 : Rat := ((63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589 : Rat) / 191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375)
def q11EdgeS003G035082P01LogH2 : Rat := ((130360103671025213385652934645649633578444254280414705855835650528134816 : Rat) / 651708720541615341714209136298630851016961117092218051420252019119234375)
def q11EdgeS003G035082P01LogH3 : Rat := ((316806496129676971146479084530402325937241187629 : Rat) / 2217305384889680963810734821973565803409284749375)
def q11EdgeS003G035082P01LogH4 : Rat := ((119764194161246642067868 : Rat) / 1077703891520930110503825)
def q11EdgeS003G035082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P01LogP1 : Rat := ((57951976763222702329 : Rat) / 293919243142071848319225)
def q11EdgeS003G035082P01LogP2 : Rat := ((3358431610765104038559597558381342024241 : Rat) / 86388521489208349239379278778190875457504600625)
def q11EdgeS003G035082P01LogP3 : Rat := ((194627750667931900435387863835261597063124053050827045157289 : Rat) / 25391248852270727599254901414232370818842640925670833172217611134515625)
def q11EdgeS003G035082P01LogP4 : Rat := ((11279062884186291276659806807713645124322881796578125465517502546408223431626081 : Rat) / 7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625)
def q11EdgeS003G035082P01LogP5 : Rat := ((653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649 : Rat) / 2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625)
def q11EdgeS003G035082P01LogP6 : Rat := ((37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521 : Rat) / 644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625)
theorem q11EdgeS003G035082P01LogH6_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 6 0 = q11EdgeS003G035082P01LogH6 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P01LogH5_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 5 1 = q11EdgeS003G035082P01LogH5 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57951976763222702329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 293919243142071848319225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH6)) = q11EdgeS003G035082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 5 0 q11EdgeS003G035082P01LogH6 q11EdgeS003G035082P01LogH5 q11EdgeS003G035082P01LogH6_exact hBridge32
theorem q11EdgeS003G035082P01LogH4_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 4 2 = q11EdgeS003G035082P01LogH4 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH4 = N3.frac (119764194161246642067868) (1077703891520930110503825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3233111674562790331511475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57951976763222702329 : Int) * (1 : Int) * (3233111674562790331511475 : Int) = (57951976763222702329 : Int) * 293919243142071848319225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH5) = N3.frac (57951976763222702329) (3233111674562790331511475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3233111674562790331511475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1077703891520930110503825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3233111674562790331511475 + (57951976763222702329 : Int) * 9) * (1077703891520930110503825 : Int) = (119764194161246642067868 : Int) * 9 * 3233111674562790331511475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH5)) = N3.frac (119764194161246642067868) (1077703891520930110503825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1077703891520930110503825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1077703891520930110503825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119764194161246642067868 : Int) * 1077703891520930110503825 = (119764194161246642067868 : Int) * 1077703891520930110503825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH5)) = q11EdgeS003G035082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 4 1 q11EdgeS003G035082P01LogH5 q11EdgeS003G035082P01LogH4 q11EdgeS003G035082P01LogH5_exact hBridge32
theorem q11EdgeS003G035082P01LogH3_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 3 3 = q11EdgeS003G035082P01LogH3 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH3 = N3.frac (316806496129676971146479084530402325937241187629) (2217305384889680963810734821973565803409284749375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P01LogH4 = N3.frac (119764194161246642067868) (1077703891520930110503825) := rfl
  have hInt19 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1077703891520930110503825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316757912127097280544390688853366543344183535625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57951976763222702329 : Int) * (119764194161246642067868 : Int) * (316757912127097280544390688853366543344183535625 : Int) = (6940571797098657441199382433683227579664572 : Int) * 293919243142071848319225 * 1077703891520930110503825 := rfl
  have hBridge23 : ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH4) = N3.frac (6940571797098657441199382433683227579664572) (316757912127097280544390688853366543344183535625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316757912127097280544390688853366543344183535625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2217305384889680963810734821973565803409284749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316757912127097280544390688853366543344183535625 + (6940571797098657441199382433683227579664572 : Int) * 7) * (2217305384889680963810734821973565803409284749375 : Int) = (316806496129676971146479084530402325937241187629 : Int) * 7 * 316757912127097280544390688853366543344183535625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH4)) = N3.frac (316806496129676971146479084530402325937241187629) (2217305384889680963810734821973565803409284749375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2217305384889680963810734821973565803409284749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2217305384889680963810734821973565803409284749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316806496129676971146479084530402325937241187629 : Int) * 2217305384889680963810734821973565803409284749375 = (316806496129676971146479084530402325937241187629 : Int) * 2217305384889680963810734821973565803409284749375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH4)) = q11EdgeS003G035082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 3 2 q11EdgeS003G035082P01LogH4 q11EdgeS003G035082P01LogH3 q11EdgeS003G035082P01LogH4_exact hBridge32
theorem q11EdgeS003G035082P01LogH2_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 2 4 = q11EdgeS003G035082P01LogH2 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH2 = N3.frac (130360103671025213385652934645649633578444254280414705855835650528134816) (651708720541615341714209136298630851016961117092218051420252019119234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P01LogH3 = N3.frac (316806496129676971146479084530402325937241187629) (2217305384889680963810734821973565803409284749375) := rfl
  have hInt19 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2217305384889680963810734821973565803409284749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57951976763222702329 : Int) * (316806496129676971146479084530402325937241187629 : Int) * (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) = (18359562702145042811107385923463375052030861971095571785246704287941 : Int) * 293919243142071848319225 * 2217305384889680963810734821973565803409284749375 := rfl
  have hBridge23 : ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH3) = N3.frac (18359562702145042811107385923463375052030861971095571785246704287941) (651708720541615341714209136298630851016961117092218051420252019119234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 651708720541615341714209136298630851016961117092218051420252019119234375 + (18359562702145042811107385923463375052030861971095571785246704287941 : Int) * 5) * (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) = (130360103671025213385652934645649633578444254280414705855835650528134816 : Int) * 5 * 651708720541615341714209136298630851016961117092218051420252019119234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH3)) = N3.frac (130360103671025213385652934645649633578444254280414705855835650528134816) (651708720541615341714209136298630851016961117092218051420252019119234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130360103671025213385652934645649633578444254280414705855835650528134816 : Int) * 651708720541615341714209136298630851016961117092218051420252019119234375 = (130360103671025213385652934645649633578444254280414705855835650528134816 : Int) * 651708720541615341714209136298630851016961117092218051420252019119234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH3)) = q11EdgeS003G035082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 2 3 q11EdgeS003G035082P01LogH3 q11EdgeS003G035082P01LogH2 q11EdgeS003G035082P01LogH3_exact hBridge32
theorem q11EdgeS003G035082P01LogH1_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 1 5 = q11EdgeS003G035082P01LogH1 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH1 = N3.frac (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589) (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P01LogH2 = N3.frac (130360103671025213385652934645649633578444254280414705855835650528134816) (651708720541615341714209136298630851016961117092218051420252019119234375) := rfl
  have hInt19 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (651708720541615341714209136298630851016961117092218051420252019119234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57951976763222702329 : Int) * (130360103671025213385652934645649633578444254280414705855835650528134816 : Int) * (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) = (7554625698794555661208694191006152087908736924865372459385784221433402072177126311549186464 : Int) * 293919243142071848319225 * 651708720541615341714209136298630851016961117092218051420252019119234375 := rfl
  have hBridge23 : ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH2) = N3.frac (7554625698794555661208694191006152087908736924865372459385784221433402072177126311549186464) (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 + (7554625698794555661208694191006152087908736924865372459385784221433402072177126311549186464 : Int) * 3) * (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) = (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589 : Int) * 3 * 191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH2)) = N3.frac (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589) (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589 : Int) * 191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 = (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589 : Int) * 191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH2)) = q11EdgeS003G035082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 1 4 q11EdgeS003G035082P01LogH2 q11EdgeS003G035082P01LogH1 q11EdgeS003G035082P01LogH2_exact hBridge32
theorem q11EdgeS003G035082P01LogH0_exact : hsum (q11EdgeS003G035082P01LogY ^ 2) 0 6 = q11EdgeS003G035082P01LogH0 := by
  have hBridge1 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt2 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge6 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge8 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P01LogH0 = N3.frac (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156) (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P01LogH1 = N3.frac (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589) (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375) := rfl
  have hInt19 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57951976763222702329 : Int) * (63857465922591992464638288861512252478254498105225488549026307756469576964141855727882413639589 : Int) * (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) = (3700666381304336710425588585741065177731627374083198339851254976748642576562025446985499227194797388626084836902781 : Int) * 293919243142071848319225 * 191549733890679593726931240501963738978499768104901869529700765916744430686209035804712593359375 := rfl
  have hBridge23 : ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH1) = N3.frac (3700666381304336710425588585741065177731627374083198339851254976748642576562025446985499227194797388626084836902781) (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 + (3700666381304336710425588585741065177731627374083198339851254976748642576562025446985499227194797388626084836902781 : Int) * 1) * (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) = (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156 : Int) * 1 * 56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH1)) = N3.frac (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156) (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156 : Int) * 56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 = (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156 : Int) * 56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P01LogY ^ 2) * q11EdgeS003G035082P01LogH1)) = q11EdgeS003G035082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 0 5 q11EdgeS003G035082P01LogH1 q11EdgeS003G035082P01LogH0 q11EdgeS003G035082P01LogH1_exact hBridge32
theorem q11EdgeS003G035082P01LogP0_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P01LogP0 := by
  have hBridge1 : q11EdgeS003G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P01LogP1_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P01LogP1 := by
  have hBridge1 : q11EdgeS003G035082P01LogP1 = N3.frac (57951976763222702329) (293919243142071848319225) := rfl
  have hBridge2 : q11EdgeS003G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt4 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge8 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge10 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57951976763222702329 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 1 * 293919243142071848319225 := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogP0 * (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57951976763222702329 : Int) * 293919243142071848319225 = (57951976763222702329 : Int) * 293919243142071848319225 := rfl
  have hBridge19 : (q11EdgeS003G035082P01LogP0 * (q11EdgeS003G035082P01LogY ^ 2)) = q11EdgeS003G035082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 0 q11EdgeS003G035082P01LogP0 q11EdgeS003G035082P01LogP1 q11EdgeS003G035082P01LogP0_exact hBridge19
theorem q11EdgeS003G035082P01LogP2_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P01LogP2 := by
  have hBridge1 : q11EdgeS003G035082P01LogP2 = N3.frac (3358431610765104038559597558381342024241) (86388521489208349239379278778190875457504600625) := rfl
  have hBridge2 : q11EdgeS003G035082P01LogP1 = N3.frac (57951976763222702329) (293919243142071848319225) := rfl
  have hBridge3 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt4 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge8 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge10 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge9.trans hBridge8
  have hInt11 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86388521489208349239379278778190875457504600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57951976763222702329 : Int) * (57951976763222702329 : Int) * (86388521489208349239379278778190875457504600625 : Int) = (3358431610765104038559597558381342024241 : Int) * 293919243142071848319225 * 293919243142071848319225 := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogP1 * (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (3358431610765104038559597558381342024241) (86388521489208349239379278778190875457504600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86388521489208349239379278778190875457504600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86388521489208349239379278778190875457504600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3358431610765104038559597558381342024241 : Int) * 86388521489208349239379278778190875457504600625 = (3358431610765104038559597558381342024241 : Int) * 86388521489208349239379278778190875457504600625 := rfl
  have hBridge19 : (q11EdgeS003G035082P01LogP1 * (q11EdgeS003G035082P01LogY ^ 2)) = q11EdgeS003G035082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 1 q11EdgeS003G035082P01LogP1 q11EdgeS003G035082P01LogP2 q11EdgeS003G035082P01LogP1_exact hBridge19
theorem q11EdgeS003G035082P01LogP3_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P01LogP3 := by
  have hBridge1 : q11EdgeS003G035082P01LogP3 = N3.frac (194627750667931900435387863835261597063124053050827045157289) (25391248852270727599254901414232370818842640925670833172217611134515625) := rfl
  have hBridge2 : q11EdgeS003G035082P01LogP2 = N3.frac (3358431610765104038559597558381342024241) (86388521489208349239379278778190875457504600625) := rfl
  have hBridge3 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt4 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge8 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge10 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge9.trans hBridge8
  have hInt11 : (86388521489208349239379278778190875457504600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25391248852270727599254901414232370818842640925670833172217611134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3358431610765104038559597558381342024241 : Int) * (57951976763222702329 : Int) * (25391248852270727599254901414232370818842640925670833172217611134515625 : Int) = (194627750667931900435387863835261597063124053050827045157289 : Int) * 86388521489208349239379278778190875457504600625 * 293919243142071848319225 := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogP2 * (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (194627750667931900435387863835261597063124053050827045157289) (25391248852270727599254901414232370818842640925670833172217611134515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25391248852270727599254901414232370818842640925670833172217611134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25391248852270727599254901414232370818842640925670833172217611134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194627750667931900435387863835261597063124053050827045157289 : Int) * 25391248852270727599254901414232370818842640925670833172217611134515625 = (194627750667931900435387863835261597063124053050827045157289 : Int) * 25391248852270727599254901414232370818842640925670833172217611134515625 := rfl
  have hBridge19 : (q11EdgeS003G035082P01LogP2 * (q11EdgeS003G035082P01LogY ^ 2)) = q11EdgeS003G035082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 2 q11EdgeS003G035082P01LogP2 q11EdgeS003G035082P01LogP3 q11EdgeS003G035082P01LogP2_exact hBridge19
theorem q11EdgeS003G035082P01LogP4_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P01LogP4 := by
  have hBridge1 : q11EdgeS003G035082P01LogP4 = N3.frac (11279062884186291276659806807713645124322881796578125465517502546408223431626081) (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625) := rfl
  have hBridge2 : q11EdgeS003G035082P01LogP3 = N3.frac (194627750667931900435387863835261597063124053050827045157289) (25391248852270727599254901414232370818842640925670833172217611134515625) := rfl
  have hBridge3 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt4 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge8 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge10 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge9.trans hBridge8
  have hInt11 : (25391248852270727599254901414232370818842640925670833172217611134515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194627750667931900435387863835261597063124053050827045157289 : Int) * (57951976763222702329 : Int) * (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 : Int) = (11279062884186291276659806807713645124322881796578125465517502546408223431626081 : Int) * 25391248852270727599254901414232370818842640925670833172217611134515625 * 293919243142071848319225 := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogP3 * (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (11279062884186291276659806807713645124322881796578125465517502546408223431626081) (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11279062884186291276659806807713645124322881796578125465517502546408223431626081 : Int) * 7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 = (11279062884186291276659806807713645124322881796578125465517502546408223431626081 : Int) * 7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 := rfl
  have hBridge19 : (q11EdgeS003G035082P01LogP3 * (q11EdgeS003G035082P01LogY ^ 2)) = q11EdgeS003G035082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 3 q11EdgeS003G035082P01LogP3 q11EdgeS003G035082P01LogP4 q11EdgeS003G035082P01LogP3_exact hBridge19
theorem q11EdgeS003G035082P01LogP5_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P01LogP5 := by
  have hBridge1 : q11EdgeS003G035082P01LogP5 = N3.frac (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649) (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625) := rfl
  have hBridge2 : q11EdgeS003G035082P01LogP4 = N3.frac (11279062884186291276659806807713645124322881796578125465517502546408223431626081) (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625) := rfl
  have hBridge3 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt4 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge8 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge10 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge9.trans hBridge8
  have hInt11 : (7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11279062884186291276659806807713645124322881796578125465517502546408223431626081 : Int) * (57951976763222702329 : Int) * (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 : Int) = (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649 : Int) * 7462976645091412742607710668907678142019471484606566345313016853899133663099053343040750390625 * 293919243142071848319225 := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogP4 * (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649) (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649 : Int) * 2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 = (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649 : Int) * 2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 := rfl
  have hBridge19 : (q11EdgeS003G035082P01LogP4 * (q11EdgeS003G035082P01LogY ^ 2)) = q11EdgeS003G035082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 4 q11EdgeS003G035082P01LogP4 q11EdgeS003G035082P01LogP5 q11EdgeS003G035082P01LogP4_exact hBridge19
theorem q11EdgeS003G035082P01LogP6_exact : (q11EdgeS003G035082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P01LogP6 := by
  have hBridge1 : q11EdgeS003G035082P01LogP6 = N3.frac (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521) (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625) := rfl
  have hBridge2 : q11EdgeS003G035082P01LogP5 = N3.frac (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649) (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625) := rfl
  have hBridge3 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hInt4 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge8 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge10 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge9.trans hBridge8
  have hInt11 : (2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (653643990175291585801384472713874893719555775918757420215858518110867650429055307359731303495842649 : Int) * (57951976763222702329 : Int) * (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 : Int) = (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521 : Int) * 2193512447112226585039158022570700422929985963323614453731202730031032549085034522904599532063626947609999168447265625 * 293919243142071848319225 := rfl
  have hBridge15 : (q11EdgeS003G035082P01LogP5 * (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521) (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521 : Int) * 644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 = (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521 : Int) * 644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 := rfl
  have hBridge19 : (q11EdgeS003G035082P01LogP5 * (q11EdgeS003G035082P01LogY ^ 2)) = q11EdgeS003G035082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01LogY ^ 2) 5 q11EdgeS003G035082P01LogP5 q11EdgeS003G035082P01LogP6 q11EdgeS003G035082P01LogP5_exact hBridge19
def q11EdgeS003G035082P01LogPositive : QI := ⟨((373341671183 : Rat) / 274877906944), ((746683342367 : Rat) / 549755813888)⟩
theorem q11EdgeS003G035082P01LogPositive_exact : logPos q11EdgeS003G035082P01LogArgument q11EdgeS003G035082P01LogK = q11EdgeS003G035082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P01LogArgument q11EdgeS003G035082P01LogK q11EdgeS003G035082P01LogDown q11EdgeS003G035082P01LogUp q11EdgeS003G035082P01LogY q11EdgeS003G035082P01LogH0 q11EdgeS003G035082P01LogP6 q11EdgeS003G035082P01LogPositive
    q11EdgeS003G035082P01LogDown_exact q11EdgeS003G035082P01LogUp_exact q11EdgeS003G035082P01LogY_exact q11EdgeS003G035082P01LogH0_exact q11EdgeS003G035082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P01LogDown = N3.frac (267265287371) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G035082P01LogUp = N3.frac (1069061149485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P01LogY = N3.frac (-7612619573) (542143194315) := rfl
  have hBridge7 : q11EdgeS003G035082P01LogH0 = N3.frac (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156) (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375) := rfl
  have hBridge8 : q11EdgeS003G035082P01LogP6 = N3.frac (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521) (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (267265287371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267265287370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (542143194315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542143194314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7612619573 : Int) * 1 < (0 : Int) * 542143194315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7612619572 rfl
  have hBridge16 : q11EdgeS003G035082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082P01LogY) = N3.frac (7612619573) (542143194315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7612619573) (542143194315))
  have hInt18 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7612619573 : Int) * (56303853475595120019382148167900385253714038019346854177440721325773250735759114779998373488860286452711938074983387156 : Int) * (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) = (-428619817003639488482832680509744563096664056770946014787162050211819957910876488187369206929462114112301638720382474713602404388 : Int) * 542143194315 * 56300152809213815682671722579314644188536306391972770979100870070796502093182552754551387989633091655323311990146484375 := rfl
  have hBridge22 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0) = N3.frac (-428619817003639488482832680509744563096664056770946014787162050211819957910876488187369206929462114112301638720382474713602404388) (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-428619817003639488482832680509744563096664056770946014787162050211819957910876488187369206929462114112301638720382474713602404388 : Int) * (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) = (-857239634007278976965665361019489126193328113541892029574324100423639915821752976374738413858924228224603277440764949427204808776 : Int) * 1 * 30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) = N3.frac (-857239634007278976965665361019489126193328113541892029574324100423639915821752976374738413858924228224603277440764949427204808776) (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349528130503652911074941087664350422285147778209418678033796396743193422856374058910490783435179676962629951593100783076029261656278718060493533935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7612619573 : Int) * (37879961330058666316060144250355557042022607854172237536325768677924720110150799058114279848333596864055095186749829521 : Int) * (349528130503652911074941087664350422285147778209418678033796396743193422856374058910490783435179676962629951593100783076029261656278718060493533935546875 : Int) = (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * 542143194315 * 644715518277939541591644756612000046527131655835879047197804528513337744445930772691803984976820389070367134473212875410490177438203369140625 := rfl
  have hBridge32 : ((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) = N3.frac (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533) (349528130503652911074941087664350422285147778209418678033796396743193422856374058910490783435179676962629951593100783076029261656278718060493533935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (542143194315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7612619573 : Int) * (-7612619573 : Int) * (293919243142071848319225 : Int) = (57951976763222702329 : Int) * 542143194315 * 542143194315 := rfl
  have hBridge37 : (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) = N3.frac (57951976763222702329) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082P01LogY ^ 2) = (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogY) := pow_two q11EdgeS003G035082P01LogY
  have hBridge39 : (q11EdgeS003G035082P01LogY ^ 2) = N3.frac (57951976763222702329) (293919243142071848319225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 293919243142071848319225 - (57951976763222702329 : Int) * 1) * (293919243142071848319225 : Int) = (293861291165308625616896 : Int) * 1 * 293919243142071848319225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2)) = N3.frac (293861291165308625616896) (293919243142071848319225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (349528130503652911074941087664350422285147778209418678033796396743193422856374058910490783435179676962629951593100783076029261656278718060493533935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (293919243142071848319225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (349459214137781455389955042690769588395200299300748109312730609688655814016236998562133777656069735927000045801021226210463569488073407751782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (293861291165308625616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * 293919243142071848319225 * (349459214137781455389955042690769588395200299300748109312730609688655814016236998562133777656069735927000045801021226210463569488073407751782400000000000 : Int) = (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * 349528130503652911074941087664350422285147778209418678033796396743193422856374058910490783435179676962629951593100783076029261656278718060493533935546875 * (293861291165308625616896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))) = N3.frac (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533) (349459214137781455389955042690769588395200299300748109312730609688655814016236998562133777656069735927000045801021226210463569488073407751782400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (349459214137781455389955042690769588395200299300748109312730609688655814016236998562133777656069735927000045801021226210463569488073407751782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * (174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 : Int) = (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * 1 * 349459214137781455389955042690769588395200299300748109312730609688655814016236998562133777656069735927000045801021226210463569488073407751782400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2)))) = N3.frac (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533) (174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G035082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1069061149485 : Int) * 274877906944 - (267265287371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G035082P01LogUp - q11EdgeS003G035082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1069061149484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (267265287371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1069061149484 : Int) = (1 : Int) * 1099511627776 * (267265287371 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082P01LogUp - q11EdgeS003G035082P01LogDown) / q11EdgeS003G035082P01LogDown) = N3.frac (1) (1069061149484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2690835948860917206502653828718925830643042304615760441708025694602649767925024888928430087951736966637900352667863441820569485058165239688724480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-857239634007278976965665361019489126193328113541892029574324100423639915821752976374738413858924228224603277440764949427204808776 : Int) * 174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 - (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * 30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125) * (2690835948860917206502653828718925830643042304615760441708025694602649767925024888928430087951736966637900352667863441820569485058165239688724480000000000 : Int) = (-75572863706236682787113615211516704270264540866068115988616845809586416417876124804752573099528113128798195549606554164277985819389859636572005272747597 : Int) * 30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 * 174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) = N3.frac (-75572863706236682787113615211516704270264540866068115988616845809586416417876124804752573099528113128798195549606554164277985819389859636572005272747597) (2690835948860917206502653828718925830643042304615760441708025694602649767925024888928430087951736966637900352667863441820569485058165239688724480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2690835948860917206502653828718925830643042304615760441708025694602649767925024888928430087951736966637900352667863441820569485058165239688724480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-75572863706236682787113615211516704270264540866068115988616845809586416417876124804752573099528113128798195549606554164277985819389859636572005272747597 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2690835948860917206502653828718925830643042304615760441708025694602649767925024888928430087951736966637900352667863441820569485058165239688724480000000000) * (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 : Int) = (178453019477458164109623870134816004156045774862829427643306320166359740087149849800492143967733421985215184799276158536592092579584550796095716977774355392545159 : Int) * 2690835948860917206502653828718925830643042304615760441708025694602649767925024888928430087951736966637900352667863441820569485058165239688724480000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogK : Rat) * L2.lo)) = N3.frac (178453019477458164109623870134816004156045774862829427643306320166359740087149849800492143967733421985215184799276158536592092579584550796095716977774355392545159) (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-857239634007278976965665361019489126193328113541892029574324100423639915821752976374738413858924228224603277440764949427204808776 : Int) * 174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 + (288365735045687716435915258365460125747419288059175105182238845141840057331080688891390731244223810920797237769029842465977814533 : Int) * 30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125) * (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 : Int) = (-377864318531183413935523667734386485442991573380552299083719126477570969123182559241611022128811579217901703575421160354508126322332867587120265780299903 : Int) * 30522744684409798798033290072673152143830724251695670533111675806777395841126572934778491639516610414846151336423354843829736328125 * 174729607068890727694977521345384794197600149650374054656365304844327907008118499281066888828034867963500022900510613105231784744036703875891200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) = N3.frac (-377864318531183413935523667734386485442991573380552299083719126477570969123182559241611022128811579217901703575421160354508126322332867587120265780299903) (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1069061149484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-377864318531183413935523667734386485442991573380552299083719126477570969123182559241611022128811579217901703575421160354508126322332867587120265780299903 : Int) * 1069061149484 + (1 : Int) * 13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000) * (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 : Int) = (-377864318518598371675968666752035148804775958812073715196900536639058437983419679533801258043874072408692110329289587919813246066507084714646665780299903 : Int) * 13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 * 1069061149484 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogUp - q11EdgeS003G035082P01LogDown) / q11EdgeS003G035082P01LogDown)) = N3.frac (-377864318518598371675968666752035148804775958812073715196900536639058437983419679533801258043874072408692110329289587919813246066507084714646665780299903) (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-377864318518598371675968666752035148804775958812073715196900536639058437983419679533801258043874072408692110329289587919813246066507084714646665780299903 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000) * (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 : Int) = (178453019477581064913203047564446448927643170212492085094992004887600279623507674033265465306923038607525567302188859245263534831118934076236528065997204361264761 : Int) * 13454179744304586032513269143594629153215211523078802208540128473013248839625124444642150439758684833189501763339317209102847425290826198443622400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogUp - q11EdgeS003G035082P01LogDown) / q11EdgeS003G035082P01LogDown)) + ((q11EdgeS003G035082P01LogK : Rat) * L2.hi)) = N3.frac (178453019477581064913203047564446448927643170212492085094992004887600279623507674033265465306923038607525567302188859245263534831118934076236528065997204361264761) (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1493366684732 : Int) * 131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 ≤ (178453019477458164109623870134816004156045774862829427643306320166359740087149849800492143967733421985215184799276158536592092579584550796095716977774355392545159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48283351710603639806453551256619949626541873161970204816553662822243040625947326174988916438427757713450839092839542145592743287709204413648711286451227678736384 rfl
  have hInt115 : (178453019477458164109623870134816004156045774862829427643306320166359740087149849800492143967733421985215184799276158536592092579584550796095716977774355392545159 : Int) * 1099511627776 < ((1493366684732 : Int)+1) * 131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83105122354870833167308842723796350697825426868096223001221029297026967573516779729719583949840648860665389064770977474552251099896520180527288713548772321263615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogK : Rat) * L2.lo))) = N3.frac (1493366684732) 1099511627776 := root129_rdn_cert (1493366684732 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1493366684734 : Int)-1) * 131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 < (178453019477581064913203047564446448927643170212492085094992004887600279623507674033265465306923038607525567302188859245263534831118934076236528065997204361264761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52025740243448989384781182222124341931575760316727059967097398364248688996776092748572009164035014822067228350875250875599942880004893920287323919543729217601535 rfl
  have hInt119 : (178453019477581064913203047564446448927643170212492085094992004887600279623507674033265465306923038607525567302188859245263534831118934076236528065997204361264761 : Int) * 1099511627776 ≤ (1493366684734 : Int) * 131388474065474472973762393980416300324367300030066427817774692119270008199464105904708500388268406574116228157610519620144994387605724594176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79362733822025483588981211758291958392791539713339367850677293755021319202688013156136491224233391752048999806735268744545051507600830673888676080456270782398464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogUp - q11EdgeS003G035082P01LogDown) / q11EdgeS003G035082P01LogDown)) + ((q11EdgeS003G035082P01LogK : Rat) * L2.hi))) = N3.frac (1493366684734) 1099511627776 := root129_rup_cert (1493366684734 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082P01LogPositive.lo = N3.frac (373341671183) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G035082P01LogPositive.hi = N3.frac (746683342367) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1493366684732 : Int) * 274877906944 = (373341671183 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogK : Rat) * L2.lo))) = q11EdgeS003G035082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1493366684734 : Int) * 549755813888 = (746683342367 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082P01LogY * q11EdgeS003G035082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P01LogY) * q11EdgeS003G035082P01LogP6) / ((1 : Rat) - (q11EdgeS003G035082P01LogY ^ 2))))) + ((q11EdgeS003G035082P01LogUp - q11EdgeS003G035082P01LogDown) / q11EdgeS003G035082P01LogDown)) + ((q11EdgeS003G035082P01LogK : Rat) * L2.hi))) = q11EdgeS003G035082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082P01LogValue : QI := ⟨((373341671183 : Rat) / 274877906944), ((746683342367 : Rat) / 549755813888)⟩
theorem q11EdgeS003G035082P01LogValue_exact : logI q11EdgeS003G035082P01LogArgument = q11EdgeS003G035082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P01LogArgument q11EdgeS003G035082P01LogK q11EdgeS003G035082P01LogPositive q11EdgeS003G035082P01LogValue q11EdgeS003G035082P01LogK_exact q11EdgeS003G035082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P01LogArgument = N3.frac (26747641899018256667554643770289352290814769) (6877376307645033297218140850739457506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6877376307645033297218140850739457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6877376307645033297218140850739457506249999 rfl
  have hInt7 : (0 : Int) * 6877376307645033297218140850739457506250000 < (26747641899018256667554643770289352290814769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26747641899018256667554643770289352290814768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P01LogPositive.lo = N3.frac (373341671183) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G035082P01LogPositive.hi = N3.frac (746683342367) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G035082P01LogValue.lo = N3.frac (373341671183) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G035082P01LogValue.hi = N3.frac (746683342367) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373341671183 : Int) * 274877906944 = (373341671183 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G035082P01LogPositive.lo = q11EdgeS003G035082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746683342367 : Int) * 549755813888 = (746683342367 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G035082P01LogPositive.hi = q11EdgeS003G035082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P01AtanMagnitude : Rat := ((5014176011639120522887 : Rat) / 1267154616975000000000)
def q11EdgeS003G035082P01AtanReduced : Rat := ((1267154616975000000000 : Rat) / 5014176011639120522887)
def q11EdgeS003G035082P01AtanRatio : Rat := ((54442456260879477113 : Rat) / 21323858663531482091548)
def q11EdgeS003G035082P01AtanDown : Rat := ((2807189573 : Rat) / 1099511627776)
def q11EdgeS003G035082P01AtanUp : Rat := ((1403594787 : Rat) / 549755813888)
def q11EdgeS003G035082P01AtanIndex : Nat := 1
theorem q11EdgeS003G035082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P01AtanArgument = q11EdgeS003G035082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P01AtanArgument = N3.frac (5014176011639120522887) (1267154616975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1267154616975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267154616974999999999 rfl
  have hInt5 : (0 : Int) * 1267154616975000000000 ≤ (5014176011639120522887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5014176011639120522887 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P01AtanMagnitude = N3.frac (5014176011639120522887) (1267154616975000000000) := rfl
  have hInt8 : (1267154616975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1267154616975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5014176011639120522887 : Int) * 1267154616975000000000 = (5014176011639120522887 : Int) * 1267154616975000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P01AtanArgument = q11EdgeS003G035082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P01AtanMagnitude = q11EdgeS003G035082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P01AtanMagnitude = N3.frac (5014176011639120522887) (1267154616975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1267154616975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267154616974999999999 rfl
  have hInt5 : (1 : Int) * 1267154616975000000000 < (5014176011639120522887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3747021394664120522886 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1267154616975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1267154616975000000000 * (5014176011639120522887 : Int) = (1267154616975000000000 : Int) * 1 * (5014176011639120522887 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P01AtanMagnitude) = N3.frac (1267154616975000000000) (5014176011639120522887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P01AtanReduced = N3.frac (1267154616975000000000) (5014176011639120522887) := rfl
  have hInt14 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1267154616975000000000 : Int) * 5014176011639120522887 = (1267154616975000000000 : Int) * 5014176011639120522887 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P01AtanMagnitude) = q11EdgeS003G035082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P01AtanIndex_exact : atIdx q11EdgeS003G035082P01AtanReduced = q11EdgeS003G035082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P01AtanReduced = N3.frac (1267154616975000000000) (5014176011639120522887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5014176011639120522887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5014176011639120522886 rfl
  have hInt12 : (1 : Int) * 5014176011639120522887 ≤ (1267154616975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5123060924160879477113 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5014176011639120522887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5014176011639120522886 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1267154616975000000000 : Int) * 8 < (3 : Int) * 5014176011639120522887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4905291099117361568660 rfl
  have hBridge25 : q11EdgeS003G035082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082P01AtanIndex]
theorem q11EdgeS003G035082P01AtanRatio_exact : (q11EdgeS003G035082P01AtanReduced - (q11EdgeS003G035082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P01AtanReduced * ((q11EdgeS003G035082P01AtanIndex : Rat) / 4)) = q11EdgeS003G035082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P01AtanReduced = N3.frac (1267154616975000000000) (5014176011639120522887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20056704046556482091548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1267154616975000000000 : Int) * 4 - (1 : Int) * 5014176011639120522887) * (20056704046556482091548 : Int) = (54442456260879477113 : Int) * 5014176011639120522887 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082P01AtanReduced - ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (54442456260879477113) (20056704046556482091548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1267154616975000000000 : Int) * (1 : Int) * (5014176011639120522887 : Int) = (316788654243750000000 : Int) * 5014176011639120522887 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082P01AtanReduced * ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (316788654243750000000) (5014176011639120522887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5014176011639120522887 + (316788654243750000000 : Int) * 1) * (5014176011639120522887 : Int) = (5330964665882870522887 : Int) * 1 * 5014176011639120522887 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P01AtanReduced * ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5330964665882870522887) (5014176011639120522887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20056704046556482091548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5014176011639120522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21323858663531482091548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5330964665882870522887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54442456260879477113 : Int) * 5014176011639120522887 * (21323858663531482091548 : Int) = (54442456260879477113 : Int) * 20056704046556482091548 * (5330964665882870522887 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P01AtanReduced - ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P01AtanReduced * ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54442456260879477113) (21323858663531482091548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P01AtanRatio = N3.frac (54442456260879477113) (21323858663531482091548) := rfl
  have hInt35 : (21323858663531482091548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21323858663531482091548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54442456260879477113 : Int) * 21323858663531482091548 = (54442456260879477113 : Int) * 21323858663531482091548 := rfl
  have hBridge38 : ((q11EdgeS003G035082P01AtanReduced - ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P01AtanReduced * ((q11EdgeS003G035082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P01AtanDown_exact : rdn q11EdgeS003G035082P01AtanRatio = q11EdgeS003G035082P01AtanDown := by
  have hBridge1 : q11EdgeS003G035082P01AtanRatio = N3.frac (54442456260879477113) (21323858663531482091548) := rfl
  have hInt2 : 0 < (21323858663531482091548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2807189573 : Int) * 21323858663531482091548 ≤ (54442456260879477113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7131984505236590061684 rfl
  have hInt4 : (54442456260879477113 : Int) * 1099511627776 < ((2807189573 : Int)+1) * 21323858663531482091548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14191874158294892029863 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P01AtanRatio) = N3.frac (2807189573) 1099511627776 := root129_rdn_cert (2807189573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2807189573 : Int) * 1099511627776 = (2807189573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P01AtanRatio) = q11EdgeS003G035082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P01AtanUp_exact : rup q11EdgeS003G035082P01AtanRatio = q11EdgeS003G035082P01AtanUp := by
  have hBridge1 : q11EdgeS003G035082P01AtanRatio = N3.frac (54442456260879477113) (21323858663531482091548) := rfl
  have hInt2 : 0 < (21323858663531482091548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2807189574 : Int)-1) * 21323858663531482091548 < (54442456260879477113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7131984505236590061683 rfl
  have hInt4 : (54442456260879477113 : Int) * 1099511627776 ≤ (2807189574 : Int) * 21323858663531482091548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14191874158294892029864 rfl
  have hBridge5 : (rup q11EdgeS003G035082P01AtanRatio) = N3.frac (2807189574) 1099511627776 := root129_rup_cert (2807189574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P01AtanUp = N3.frac (1403594787) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2807189574 : Int) * 549755813888 = (1403594787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P01AtanRatio) = q11EdgeS003G035082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P01AtanH0 : Rat := ((8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G035082P01AtanH1 : Rat := ((2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G035082P01AtanH2 : Rat := ((1224419314960383015978557113795392611982399102733807414324099198556005442413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G035082P01AtanH3 : Rat := ((144687928542677205874525504404700040946321368661199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G035082P01AtanH4 : Rat := ((13298113092941232082466975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G035082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P01AtanP1 : Rat := ((7880313298759922329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P01AtanP2 : Rat := ((62099337686612488873909144030112784241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P01AtanP3 : Rat := ((489362236615995625970111307609842710159916889951095217289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P01AtanP4 : Rat := ((3856327741115930141415978762639031973829659870084814215924779182745017946081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P01AtanP5 : Rat := ((30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P01AtanP6 : Rat := ((239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P01AtanH6_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 6 0 = q11EdgeS003G035082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P01AtanH5_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 5 1 = q11EdgeS003G035082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7880313298759922329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH6)) = q11EdgeS003G035082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P01AtanDown ^ 2) 5 0 q11EdgeS003G035082P01AtanH6 q11EdgeS003G035082P01AtanH5 q11EdgeS003G035082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_415377c59e8f8636 : q11EdgeS003G035082P01AtanH4 = N3.frac (13298113092941232082466975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanH4_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 4 2 = q11EdgeS003G035082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH4 = N3.frac (13298113092941232082466975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_415377c59e8f8636
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7880313298759922329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7880313298759922329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH5) = N3.frac (-7880313298759922329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7880313298759922329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298113092941232082466975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH5)) = N3.frac (13298113092941232082466975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298113092941232082466975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298113092941232082466975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH5)) = q11EdgeS003G035082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P01AtanDown ^ 2) 4 1 q11EdgeS003G035082P01AtanH5 q11EdgeS003G035082P01AtanH4 q11EdgeS003G035082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff26e87f6b2e60b4 : q11EdgeS003G035082P01AtanH3 = N3.frac (144687928542677205874525504404700040946321368661199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanH3_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 3 3 = q11EdgeS003G035082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH3 = N3.frac (144687928542677205874525504404700040946321368661199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff26e87f6b2e60b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P01AtanH4 = N3.frac (13298113092941232082466975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_415377c59e8f8636
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7880313298759922329 : Int) * (13298113092941232082466975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-104793297454718234184862030282571373707584775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH4) = N3.frac (-104793297454718234184862030282571373707584775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-104793297454718234184862030282571373707584775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687928542677205874525504404700040946321368661199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH4)) = N3.frac (144687928542677205874525504404700040946321368661199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687928542677205874525504404700040946321368661199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687928542677205874525504404700040946321368661199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH4)) = q11EdgeS003G035082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P01AtanDown ^ 2) 3 2 q11EdgeS003G035082P01AtanH4 q11EdgeS003G035082P01AtanH3 q11EdgeS003G035082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff64f000e4aa9d22 : q11EdgeS003G035082P01AtanH2 = N3.frac (1224419314960383015978557113795392611982399102733807414324099198556005442413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanH2_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 2 4 = q11EdgeS003G035082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH2 = N3.frac (1224419314960383015978557113795392611982399102733807414324099198556005442413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff64f000e4aa9d22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P01AtanH3 = N3.frac (144687928542677205874525504404700040946321368661199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff26e87f6b2e60b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7880313298759922329 : Int) * (144687928542677205874525504404700040946321368661199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1140186207464884533610843889983897209447560199304730834779787956012471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH3) = N3.frac (-1140186207464884533610843889983897209447560199304730834779787956012471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1140186207464884533610843889983897209447560199304730834779787956012471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224419314960383015978557113795392611982399102733807414324099198556005442413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH3)) = N3.frac (1224419314960383015978557113795392611982399102733807414324099198556005442413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224419314960383015978557113795392611982399102733807414324099198556005442413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224419314960383015978557113795392611982399102733807414324099198556005442413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH3)) = q11EdgeS003G035082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P01AtanDown ^ 2) 2 3 q11EdgeS003G035082P01AtanH3 q11EdgeS003G035082P01AtanH2 q11EdgeS003G035082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bee27a3e86d6b2fe : q11EdgeS003G035082P01AtanH1 = N3.frac (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanH1_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 1 5 = q11EdgeS003G035082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH1 = N3.frac (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bee27a3e86d6b2fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P01AtanH2 = N3.frac (1224419314960383015978557113795392611982399102733807414324099198556005442413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff64f000e4aa9d22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7880313298759922329 : Int) * (1224419314960383015978557113795392611982399102733807414324099198556005442413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9648807810940820201486448910928800987310766574383548754426179793582669509401250200809162339877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH2) = N3.frac (-9648807810940820201486448910928800987310766574383548754426179793582669509401250200809162339877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9648807810940820201486448910928800987310766574383548754426179793582669509401250200809162339877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH2)) = N3.frac (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH2)) = q11EdgeS003G035082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P01AtanDown ^ 2) 1 4 q11EdgeS003G035082P01AtanH2 q11EdgeS003G035082P01AtanH1 q11EdgeS003G035082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a4c93c76e791b8f : q11EdgeS003G035082P01AtanH0 = N3.frac (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanH0_exact : hsum (-q11EdgeS003G035082P01AtanDown ^ 2) 0 6 = q11EdgeS003G035082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge8 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (-7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P01AtanH0 = N3.frac (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a4c93c76e791b8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P01AtanH1 = N3.frac (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bee27a3e86d6b2fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7880313298759922329 : Int) * (2467055377680840204346048584176921763565136412555359565740078630854870200607130434026320401249405403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19441169301515507930500402758406954120162835295663219952904820528920895911710661856716192113406447458471611757712943587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH1) = N3.frac (-19441169301515507930500402758406954120162835295663219952904820528920895911710661856716192113406447458471611757712943587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19441169301515507930500402758406954120162835295663219952904820528920895911710661856716192113406447458471611757712943587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH1)) = N3.frac (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P01AtanDown ^ 2)) * q11EdgeS003G035082P01AtanH1)) = q11EdgeS003G035082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P01AtanDown ^ 2) 0 5 q11EdgeS003G035082P01AtanH1 q11EdgeS003G035082P01AtanH0 q11EdgeS003G035082P01AtanH1_exact hBridge33
theorem q11EdgeS003G035082P01AtanP0_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9d420a9c8445a1c : q11EdgeS003G035082P01AtanP1 = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanP1_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP1 = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9d420a9c8445a1c
  have hBridge2 : q11EdgeS003G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge10 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7880313298759922329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01AtanP0 * (q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7880313298759922329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7880313298759922329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P01AtanP0 * (q11EdgeS003G035082P01AtanDown ^ 2)) = q11EdgeS003G035082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01AtanDown ^ 2) 0 q11EdgeS003G035082P01AtanP0 q11EdgeS003G035082P01AtanP1 q11EdgeS003G035082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f4a8e6e540be283 : q11EdgeS003G035082P01AtanP2 = N3.frac (62099337686612488873909144030112784241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanP2_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP2 = N3.frac (62099337686612488873909144030112784241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f4a8e6e540be283
  have hBridge2 : q11EdgeS003G035082P01AtanP1 = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9d420a9c8445a1c
  have hBridge3 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge10 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7880313298759922329 : Int) * (7880313298759922329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62099337686612488873909144030112784241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01AtanP1 * (q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (62099337686612488873909144030112784241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62099337686612488873909144030112784241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62099337686612488873909144030112784241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P01AtanP1 * (q11EdgeS003G035082P01AtanDown ^ 2)) = q11EdgeS003G035082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01AtanDown ^ 2) 1 q11EdgeS003G035082P01AtanP1 q11EdgeS003G035082P01AtanP2 q11EdgeS003G035082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2cef17c4bb1df29e : q11EdgeS003G035082P01AtanP3 = N3.frac (489362236615995625970111307609842710159916889951095217289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanP3_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP3 = N3.frac (489362236615995625970111307609842710159916889951095217289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cef17c4bb1df29e
  have hBridge2 : q11EdgeS003G035082P01AtanP2 = N3.frac (62099337686612488873909144030112784241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f4a8e6e540be283
  have hBridge3 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge10 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62099337686612488873909144030112784241 : Int) * (7880313298759922329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (489362236615995625970111307609842710159916889951095217289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01AtanP2 * (q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (489362236615995625970111307609842710159916889951095217289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489362236615995625970111307609842710159916889951095217289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (489362236615995625970111307609842710159916889951095217289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P01AtanP2 * (q11EdgeS003G035082P01AtanDown ^ 2)) = q11EdgeS003G035082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01AtanDown ^ 2) 2 q11EdgeS003G035082P01AtanP2 q11EdgeS003G035082P01AtanP3 q11EdgeS003G035082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6dbe7f7ff80212f5 : q11EdgeS003G035082P01AtanP4 = N3.frac (3856327741115930141415978762639031973829659870084814215924779182745017946081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanP4_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP4 = N3.frac (3856327741115930141415978762639031973829659870084814215924779182745017946081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6dbe7f7ff80212f5
  have hBridge2 : q11EdgeS003G035082P01AtanP3 = N3.frac (489362236615995625970111307609842710159916889951095217289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cef17c4bb1df29e
  have hBridge3 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge10 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489362236615995625970111307609842710159916889951095217289 : Int) * (7880313298759922329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3856327741115930141415978762639031973829659870084814215924779182745017946081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01AtanP3 * (q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (3856327741115930141415978762639031973829659870084814215924779182745017946081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3856327741115930141415978762639031973829659870084814215924779182745017946081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3856327741115930141415978762639031973829659870084814215924779182745017946081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P01AtanP3 * (q11EdgeS003G035082P01AtanDown ^ 2)) = q11EdgeS003G035082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01AtanDown ^ 2) 3 q11EdgeS003G035082P01AtanP3 q11EdgeS003G035082P01AtanP4 q11EdgeS003G035082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c03940667b3d6300 : q11EdgeS003G035082P01AtanP5 = N3.frac (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanP5_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP5 = N3.frac (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c03940667b3d6300
  have hBridge2 : q11EdgeS003G035082P01AtanP4 = N3.frac (3856327741115930141415978762639031973829659870084814215924779182745017946081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6dbe7f7ff80212f5
  have hBridge3 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge10 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3856327741115930141415978762639031973829659870084814215924779182745017946081 : Int) * (7880313298759922329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01AtanP4 * (q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P01AtanP4 * (q11EdgeS003G035082P01AtanDown ^ 2)) = q11EdgeS003G035082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01AtanDown ^ 2) 4 q11EdgeS003G035082P01AtanP4 q11EdgeS003G035082P01AtanP5 q11EdgeS003G035082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_699ce0e842abe246 : q11EdgeS003G035082P01AtanP6 = N3.frac (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanP6_exact : (q11EdgeS003G035082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P01AtanP6 = N3.frac (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_699ce0e842abe246
  have hBridge2 : q11EdgeS003G035082P01AtanP5 = N3.frac (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c03940667b3d6300
  have hBridge3 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2807189573 : Int) * (2807189573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7880313298759922329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P01AtanDown ^ 2) = (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanDown) := pow_two q11EdgeS003G035082P01AtanDown
  have hBridge10 : (q11EdgeS003G035082P01AtanDown ^ 2) = N3.frac (7880313298759922329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30389070782692675211455484684976079176336248024904416031364170207997004149113061935870669942649 : Int) * (7880313298759922329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P01AtanP5 * (q11EdgeS003G035082P01AtanDown ^ 2)) = N3.frac (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P01AtanP5 * (q11EdgeS003G035082P01AtanDown ^ 2)) = q11EdgeS003G035082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P01AtanDown ^ 2) 5 q11EdgeS003G035082P01AtanP5 q11EdgeS003G035082P01AtanP6 q11EdgeS003G035082P01AtanP5_exact hBridge19
def q11EdgeS003G035082P01AtanSeries : QI := ⟨((394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227 : Rat) / (45045 * 2 ^ 520)), ((394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G035082P01AtanShifted : QI := ⟨((3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G035082P01AtanPositive : QI := ⟨((19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G035082P01AtanValue : QI := ⟨((1454944754039 : Rat) / 1099511627776), ((1454944754041 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_05f0cf0b8a0f0967 : q11EdgeS003G035082P01AtanSeries.lo = N3.frac (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9580ee0ca0ced5a8 : q11EdgeS003G035082P01AtanSeries.hi = N3.frac (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanSeries_exact : atser q11EdgeS003G035082P01AtanRatio = q11EdgeS003G035082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P01AtanRatio q11EdgeS003G035082P01AtanDown q11EdgeS003G035082P01AtanUp q11EdgeS003G035082P01AtanH0 q11EdgeS003G035082P01AtanP6 q11EdgeS003G035082P01AtanSeries
    q11EdgeS003G035082P01AtanDown_exact q11EdgeS003G035082P01AtanUp_exact q11EdgeS003G035082P01AtanH0_exact q11EdgeS003G035082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P01AtanDown = N3.frac (2807189573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P01AtanUp = N3.frac (1403594787) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G035082P01AtanH0 = N3.frac (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a4c93c76e791b8f
  have hBridge7 : q11EdgeS003G035082P01AtanP6 = N3.frac (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_699ce0e842abe246
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2807189573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2807189573 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2807189573 : Int) * (8947476386401836747649829430587677737598310409317963808738281765592815089392443028729864432923564179477946019273812351604253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (25117262416570955106050833432774256207270207043454750045481470858308180682659528975247014869806587270626790648762303065382068844053969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanH0) = N3.frac (25117262416570955106050833432774256207270207043454750045481470858308180682659528975247014869806587270626790648762303065382068844053969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2807189573 : Int) * (239475398625809690161357288535982156946814275627050348117090469403753415012030334696755924867853900192010124509521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) = N3.frac (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) / (13 : Rat)) = N3.frac (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((25117262416570955106050833432774256207270207043454750045481470858308180682659528975247014869806587270626790648762303065382068844053969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanH0) - ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) / (13 : Rat))) = N3.frac (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((25117262416570955106050833432774256207270207043454750045481470858308180682659528975247014869806587270626790648762303065382068844053969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (672252842012391490903322867905761546295146550107803773980316548807892113684913225120433349215010871506393519433559090424533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394743791694573923461212517019139638334453494020222802677585631878263692046034442517699770968618900364007687299341993531760954232149652717284337419081721969917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanH0) + ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) / (13 : Rat))) = N3.frac (394743791694573923461212517019139638334453494020222802677585631878263692046034442517699770968618900364007687299341993531760954232149652717284337419081721969917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1403594787 : Int) * 1099511627776 - (2807189573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G035082P01AtanUp - q11EdgeS003G035082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((394743791694573923461212517019139638334453494020222802677585631878263692046034442517699770968618900364007687299341993531760954232149652717284337419081721969917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanH0) + ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P01AtanUp - q11EdgeS003G035082P01AtanDown)) = N3.frac (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082P01AtanSeries.lo = N3.frac (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05f0cf0b8a0f0967
  have hBridge52 : q11EdgeS003G035082P01AtanSeries.hi = N3.frac (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9580ee0ca0ced5a8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanH0) - ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) / (13 : Rat))) = q11EdgeS003G035082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanH0) + ((q11EdgeS003G035082P01AtanDown * q11EdgeS003G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P01AtanUp - q11EdgeS003G035082P01AtanDown)) = q11EdgeS003G035082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05de37801ef9900c : q11EdgeS003G035082P01AtanShifted.lo = N3.frac (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5f4cd0625dd64ee : q11EdgeS003G035082P01AtanShifted.hi = N3.frac (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanShifted_exact : atanS q11EdgeS003G035082P01AtanReduced = q11EdgeS003G035082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P01AtanReduced q11EdgeS003G035082P01AtanRatio q11EdgeS003G035082P01AtanIndex q11EdgeS003G035082P01AtanSeries q11EdgeS003G035082P01AtanShifted
    q11EdgeS003G035082P01AtanIndex_exact q11EdgeS003G035082P01AtanRatio_exact q11EdgeS003G035082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P01AtanSeries.lo = N3.frac (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05f0cf0b8a0f0967
  have hBridge9 : q11EdgeS003G035082P01AtanSeries.hi = N3.frac (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9580ee0ca0ced5a8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (394743791694573923461212517019134979622258348147190842650111044950747866680442195437546087374935661671659850850691908928650894206810113410194662854585079956227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082P01AtanSeries.lo) = N3.frac (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (394743791835193086910196387081723685550486670262668406013929257368714417292359312492836113326938088776502683140236397644124715560475106781757878230703562947837 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082P01AtanSeries.hi) = N3.frac (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P01AtanShifted.lo = N3.frac (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05de37801ef9900c
  have hBridge21 : q11EdgeS003G035082P01AtanShifted.hi = N3.frac (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f4cd0625dd64ee
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082P01AtanSeries.lo) = q11EdgeS003G035082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082P01AtanSeries.hi) = q11EdgeS003G035082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5319809680581c21 : q11EdgeS003G035082P01AtanPositive.lo = N3.frac (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c258011e7aab4ca1 : q11EdgeS003G035082P01AtanPositive.hi = N3.frac (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P01AtanPositive_exact : atanP q11EdgeS003G035082P01AtanMagnitude = q11EdgeS003G035082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P01AtanMagnitude q11EdgeS003G035082P01AtanReduced q11EdgeS003G035082P01AtanShifted q11EdgeS003G035082P01AtanPositive
    q11EdgeS003G035082P01AtanReduced_exact q11EdgeS003G035082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P01AtanMagnitude = N3.frac (5014176011639120522887) (1267154616975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1267154616975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267154616974999999999 rfl
  have hInt7 : (1 : Int) * 1267154616975000000000 < (5014176011639120522887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3747021394664120522886 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P01AtanShifted.lo = N3.frac (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05de37801ef9900c
  have hBridge24 : q11EdgeS003G035082P01AtanShifted.hi = N3.frac (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f4cd0625dd64ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3649853147995903856939221053941518584026330027008321649401581414520478835785900519135483788042353630382737307655535739423021360186542350232331402900280836737447179680682535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P01AtanShifted.hi) = N3.frac (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3649853147982493368452148235122170056066545705832736959227886811028417054591395712276057020822032943663538743955514023386756355675634771895439715952881151906576799555219690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P01AtanShifted.lo) = N3.frac (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P01AtanPositive.lo = N3.frac (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5319809680581c21
  have hBridge46 : q11EdgeS003G035082P01AtanPositive.hi = N3.frac (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c258011e7aab4ca1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P01AtanShifted.hi) = q11EdgeS003G035082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P01AtanShifted.lo) = q11EdgeS003G035082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P01AtanValue_exact : atanI q11EdgeS003G035082P01AtanArgument = q11EdgeS003G035082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P01AtanArgument q11EdgeS003G035082P01AtanMagnitude q11EdgeS003G035082P01AtanPositive q11EdgeS003G035082P01AtanValue
    q11EdgeS003G035082P01AtanMagnitude_exact q11EdgeS003G035082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P01AtanArgument = N3.frac (5014176011639120522887) (1267154616975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1267154616975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267154616974999999999 rfl
  have hInt7 : (0 : Int) * 1267154616975000000000 ≤ (5014176011639120522887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5014176011639120522887 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P01AtanPositive.lo = N3.frac (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5319809680581c21
  have hBridge10 : q11EdgeS003G035082P01AtanPositive.hi = N3.frac (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c258011e7aab4ca1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1454944754039 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4260962900080522402359967561912942694616313513262961377421584904488096399340771903164927794679180146096187217625685995652741141653436496519838591096381046472957197164899991552 rfl
  have hInt13 : (19511519830464593073033747573923879872903102786923604908486200912152138318398801133473122159657533721103939518342317354987207855273189745174772369078334107406037740051463476627 : Int) * 1099511627776 < ((1454944754039 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10484025093187648651114445427446977686543550583138023966805901063100938286564084629306762336202855129789981851026908344208277990457504256488879761429963145527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P01AtanPositive.lo) = N3.frac (1454944754039) 1099511627776 := root129_rdn_cert (1454944754039 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1454944754041 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4260963013566522652471493458965212386592779151399764372221775767636401477020820135912343190557777756402025978682944380678475702162475909037056489226259187613317128443444330495 rfl
  have hInt17 : (19511519830478003561594545332709569256130259173045989200565694836126205026314443370170494100307378690485496532696749247402903705127360295210969151686288496001951711939558042221 : Int) * 1099511627776 ≤ (1454944754041 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10484024979701648401002919530394707994567084945001220972005710199952633208884036396559346940324257519484143089969649959182543429948464843971661863300085004386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G035082P01AtanPositive.hi) = N3.frac (1454944754041) 1099511627776 := root129_rup_cert (1454944754041 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P01AtanValue.lo = N3.frac (1454944754039) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082P01AtanValue.hi = N3.frac (1454944754041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1454944754039 : Int) * 1099511627776 = (1454944754039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P01AtanPositive.lo) = q11EdgeS003G035082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1454944754041 : Int) * 1099511627776 = (1454944754041 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P01AtanPositive.hi) = q11EdgeS003G035082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P01 : EV := ⟨⟨((28407070111 : Rat) / 1099511627776), ((28407070115 : Rat) / 1099511627776)⟩, ⟨((373341671183 : Rat) / 549755813888), ((746683342367 : Rat) / 1099511627776)⟩, ⟨((1454944754039 : Rat) / 1099511627776), ((1454944754041 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082P01AtU_exact : edge q11EdgeS003G035082P01U q11EdgeS003G035082Y = q11EdgeS003G035082P01 := by
  refine q11Edge082_exact q11EdgeS003G035082P01U q11EdgeS003G035082Y q11EdgeS003G035082P01LogArgument q11EdgeS003G035082P01AtanArgument q11EdgeS003G035082P01LogValue q11EdgeS003G035082P01AtanValue q11EdgeS003G035082P01
    q11EdgeS003G035082P01LogArgument_exact q11EdgeS003G035082P01AtanArgument_exact q11EdgeS003G035082P01LogValue_exact q11EdgeS003G035082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P01U = N3.frac (5014176011639120522887) (2622475225363441502500) := rfl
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
  have hInt17 : 0 < (2622475225363441502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622475225363441502499 rfl
  have hInt18 : (0 : Int) * 2622475225363441502500 ≤ (5014176011639120522887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5014176011639120522887 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P01LogValue.lo = N3.frac (373341671183) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G035082P01LogValue.hi = N3.frac (746683342367) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373341671183 : Int) * (549755813888 : Int) = (373341671183 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) = N3.frac (373341671183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746683342367 : Int) * (1099511627776 : Int) = (746683342367 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) = N3.frac (746683342367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P01AtanValue.lo = N3.frac (1454944754039) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082P01AtanValue.hi = N3.frac (1454944754041) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373341671183 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176414142705 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) - (1 : Rat)) = N3.frac (-176414142705) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (288344200384159000761513017344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5014176011639120522887 : Int) * (-176414142705 : Int) * (288344200384159000761513017344000 : Int) = (-176914312493058309777056287317867 : Int) * 2622475225363441502500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) - (1 : Rat))) = N3.frac (-176914312493058309777056287317867) (288344200384159000761513017344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1454944754039 : Int) * (9010756262004968773797281792 : Int) = (5761374882887733216287578125 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.lo) = N3.frac (5761374882887733216287578125) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (288344200384159000761513017344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (288344200384159000761513017344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-176914312493058309777056287317867 : Int) * 9010756262004968773797281792 + (5761374882887733216287578125 : Int) * 288344200384159000761513017344000) * (288344200384159000761513017344000 : Int) = (7449683759349153144146212682133 : Int) * 288344200384159000761513017344000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.lo)) = N3.frac (7449683759349153144146212682133) (288344200384159000761513017344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746683342367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-352828285409 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) - (1 : Rat)) = N3.frac (-352828285409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2622475225363441502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5014176011639120522887 : Int) * (-352828285409 : Int) * (2883442003841590007615130173440000 : Int) = (-1769143124925568921758923752655783 : Int) * 2622475225363441502500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1769143124925568921758923752655783) (2883442003841590007615130173440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1454944754041 : Int) * (9010756262004968773797281792 : Int) = (5761374882895652932643671875 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.hi) = N3.frac (5761374882895652932643671875) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1769143124925568921758923752655783 : Int) * 9010756262004968773797281792 + (5761374882895652932643671875 : Int) * 2883442003841590007615130173440000) * (2883442003841590007615130173440000 : Int) = (74496837601040016687051247344217 : Int) * 2883442003841590007615130173440000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.hi)) = N3.frac (74496837601040016687051247344217) (2883442003841590007615130173440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (288344200384159000761513017344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (28407070111 : Int) * 288344200384159000761513017344000 ≤ (7449683759349153144146212682133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245380563443307997747382696542208 rfl
  have hInt80 : (7449683759349153144146212682133 : Int) * 1099511627776 < ((28407070111 : Int)+1) * 288344200384159000761513017344000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42963636940851003014130320801791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.lo))) = N3.frac (28407070111) 1099511627776 := root129_rdn_cert (28407070111 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2883442003841590007615130173440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((28407070115 : Int)-1) * 2883442003841590007615130173440000 < (74496837601040016687051247344217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103126922529122984824170078011391 rfl
  have hInt84 : (74496837601040016687051247344217 : Int) * 1099511627776 ≤ (28407070115 : Int) * 2883442003841590007615130173440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780315081312467022790960095428608 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.hi))) = N3.frac (28407070115) 1099511627776 := root129_rup_cert (28407070115 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P01.g.lo = N3.frac (28407070111) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (28407070111 : Int) * 1099511627776 = (28407070111 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.lo))) = q11EdgeS003G035082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P01.g.hi = N3.frac (28407070115) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28407070115 : Int) * 1099511627776 = (28407070115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P01AtanValue.hi))) = q11EdgeS003G035082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P01.l.lo = N3.frac (373341671183) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373341671183 : Int) * 549755813888 = (373341671183 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.lo) = q11EdgeS003G035082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P01.l.hi = N3.frac (746683342367) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746683342367 : Int) * 1099511627776 = (746683342367 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P01LogValue.hi) = q11EdgeS003G035082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P01.a.lo = N3.frac (1454944754039) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1454944754039 : Int) * 1099511627776 = (1454944754039 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082P01AtanValue.lo = q11EdgeS003G035082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P01.a.hi = N3.frac (1454944754041) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1454944754041 : Int) * 1099511627776 = (1454944754041 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082P01AtanValue.hi = q11EdgeS003G035082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P01_exact : edge (q11EdgeS003G035082X - pinnedEdge 1) q11EdgeS003G035082Y = q11EdgeS003G035082P01 := by
  rw [q11EdgeS003G035082P01U_exact]
  exact q11EdgeS003G035082P01AtU_exact

end Li2Lean.P0.Q11Data
end
