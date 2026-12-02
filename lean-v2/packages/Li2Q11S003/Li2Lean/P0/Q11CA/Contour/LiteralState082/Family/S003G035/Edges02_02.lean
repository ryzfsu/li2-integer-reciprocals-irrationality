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
def q11EdgeS003G035082P02U : Rat := ((9372733216937380670149 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082P02LogArgument : Rat := ((94270851249165576375764926459136988339682201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082P02AtanArgument : Rat := ((9372733216937380670149 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082P02U_exact : q11EdgeS003G035082X - pinnedEdge 2 = q11EdgeS003G035082P02U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (16 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (9372733216937380670149 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 2) = N3.frac (9372733216937380670149) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P02U = N3.frac (9372733216937380670149) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9372733216937380670149 : Int) * 5244950450726883005000 = (9372733216937380670149 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 2) = q11EdgeS003G035082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P02LogArgument_exact : q11EdgeS003G035082P02U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P02LogArgument := by
  have hBridge1 : q11EdgeS003G035082P02U = N3.frac (9372733216937380670149) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9372733216937380670149 : Int) * (9372733216937380670149 : Int) * (27509505230580133188872563402957830025000000 : Int) = (87848127955881340543162426459136988339682201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082P02U * q11EdgeS003G035082P02U) = N3.frac (87848127955881340543162426459136988339682201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02U ^ 2) = (q11EdgeS003G035082P02U * q11EdgeS003G035082P02U) := pow_two q11EdgeS003G035082P02U
  have hBridge8 : (q11EdgeS003G035082P02U ^ 2) = N3.frac (87848127955881340543162426459136988339682201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((87848127955881340543162426459136988339682201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (94270851249165576375764926459136988339682201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P02U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (94270851249165576375764926459136988339682201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P02LogArgument = N3.frac (94270851249165576375764926459136988339682201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94270851249165576375764926459136988339682201 : Int) * 27509505230580133188872563402957830025000000 = (94270851249165576375764926459136988339682201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P02U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P02AtanArgument_exact : q11EdgeS003G035082P02U / q11EdgeS003G035082Y = q11EdgeS003G035082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P02U = N3.frac (9372733216937380670149) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9372733216937380670149 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (9372733216937380670149 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P02U / q11EdgeS003G035082Y) = N3.frac (9372733216937380670149) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P02AtanArgument = N3.frac (9372733216937380670149) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9372733216937380670149 : Int) * 2534309233950000000000 = (9372733216937380670149 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P02U / q11EdgeS003G035082Y) = q11EdgeS003G035082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P02LogK : Int := 2
def q11EdgeS003G035082P02LogDown : Rat := ((14718193573 : Rat) / 17179869184)
def q11EdgeS003G035082P02LogUp : Rat := ((941964388673 : Rat) / 1099511627776)
def q11EdgeS003G035082P02LogY : Rat := ((-2461675611 : Rat) / 31898062757)
theorem q11EdgeS003G035082P02LogK_exact : logRed q11EdgeS003G035082P02LogArgument = q11EdgeS003G035082P02LogK := by
  have hBridge1 : q11EdgeS003G035082P02LogArgument = N3.frac (94270851249165576375764926459136988339682201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5479488625382002923302160936730885734157801 : Int) * 94270851249165576375764926459136988339682201 + (-18777366324664654241307162501025761463861629 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P02LogArgument.num = (94270851249165576375764926459136988339682201 : Int) ∧ q11EdgeS003G035082P02LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (5479488625382002923302160936730885734157801) (-18777366324664654241307162501025761463861629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 94270851249165576375764926459136988339682201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (94270851249165576375764926459136988339682201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 94270851249165576375764926459136988339682201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (94270851249165576375764926459136988339682201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (94270851249165576375764926459136988339682201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P02LogArgument / pow2z (2 : Int)) = N3.frac (94270851249165576375764926459136988339682201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (94270851249165576375764926459136988339682201 : Int) * 3 ≤ (4 : Int) * 110038020922320532755490253611831320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157339529941785401894666235069914315380953397 rfl
  have hBridge42 : (q11EdgeS003G035082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (110038020922320532755490253611831320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110038020922320532755490253611831320099999999 rfl
  have hInt45 : (2 : Int) * 110038020922320532755490253611831320100000000 ≤ (94270851249165576375764926459136988339682201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62736511902855663616314272153748324819046603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 94270851249165576375764926459136988339682201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G035082P02LogDown_exact : rdn (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK) = q11EdgeS003G035082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogArgument = N3.frac (94270851249165576375764926459136988339682201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (110038020922320532755490253611831320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94270851249165576375764926459136988339682201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (94270851249165576375764926459136988339682201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK) = N3.frac (94270851249165576375764926459136988339682201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (110038020922320532755490253611831320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (941964388672 : Int) * 110038020922320532755490253611831320100000000 ≤ (94270851249165576375764926459136988339682201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28799606003816533091712573155062528844414976 rfl
  have hInt18 : (94270851249165576375764926459136988339682201 : Int) * 1099511627776 < ((941964388672 : Int)+1) * 110038020922320532755490253611831320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81238414918503999663777680456768791255585023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK)) = N3.frac (941964388672) 1099511627776 := root129_rdn_cert (941964388672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P02LogDown = N3.frac (14718193573) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (941964388672 : Int) * 17179869184 = (14718193573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK)) = q11EdgeS003G035082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P02LogUp_exact : rup (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK) = q11EdgeS003G035082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogArgument = N3.frac (94270851249165576375764926459136988339682201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (110038020922320532755490253611831320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94270851249165576375764926459136988339682201 : Int) * 1 * (110038020922320532755490253611831320100000000 : Int) = (94270851249165576375764926459136988339682201 : Int) * 27509505230580133188872563402957830025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK) = N3.frac (94270851249165576375764926459136988339682201) (110038020922320532755490253611831320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (110038020922320532755490253611831320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((941964388673 : Int)-1) * 110038020922320532755490253611831320100000000 < (94270851249165576375764926459136988339682201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28799606003816533091712573155062528844414975 rfl
  have hInt18 : (94270851249165576375764926459136988339682201 : Int) * 1099511627776 ≤ (941964388673 : Int) * 110038020922320532755490253611831320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81238414918503999663777680456768791255585024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK)) = N3.frac (941964388673) 1099511627776 := root129_rup_cert (941964388673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P02LogUp = N3.frac (941964388673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (941964388673 : Int) * 1099511627776 = (941964388673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P02LogArgument / pow2z q11EdgeS003G035082P02LogK)) = q11EdgeS003G035082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P02LogY_exact : logCoordinate q11EdgeS003G035082P02LogDown = q11EdgeS003G035082P02LogY := by
  have hBridge1 : q11EdgeS003G035082P02LogDown = N3.frac (14718193573) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((14718193573 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-2461675611 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P02LogDown - (1 : Rat)) = N3.frac (-2461675611) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((14718193573 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (31898062757 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P02LogDown + (1 : Rat)) = N3.frac (31898062757) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2461675611 : Int) * 17179869184 * (31898062757 : Int) = (-2461675611 : Int) * 17179869184 * (31898062757 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P02LogDown - (1 : Rat)) / (q11EdgeS003G035082P02LogDown + (1 : Rat))) = N3.frac (-2461675611) (31898062757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P02LogDown = ((q11EdgeS003G035082P02LogDown - (1 : Rat)) / (q11EdgeS003G035082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P02LogDown = N3.frac (-2461675611) (31898062757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt23 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2461675611 : Int) * 31898062757 = (-2461675611 : Int) * 31898062757 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P02LogDown = q11EdgeS003G035082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P02LogH0 : Rat := ((420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628 : Rat) / 419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865)
def q11EdgeS003G035082P02LogH1 : Rat := ((414124528927682896348244813832502924357932792568370610829852440718877222336930473089409 : Rat) / 1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155)
def q11EdgeS003G035082P02LogH2 : Rat := ((81457061540118058090551979243431050806777112355381641318695415648 : Rat) / 405552028883043677644702280518363934451800477985008064264251649865)
def q11EdgeS003G035082P02LogH3 : Rat := ((11441073484575001432556770151340276349172935 : Rat) / 79716451410865941931161091028660320824970877)
def q11EdgeS003G035082P02LogH4 : Rat := ((11246889105468744861428 : Rat) / 100731154357301533663851)
def q11EdgeS003G035082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P02LogP1 : Rat := ((6059846813792223321 : Rat) / 1017486407649510441049)
def q11EdgeS003G035082P02LogP2 : Rat := ((36721743406627760903519869736336269041 : Rat) / 1035278589751505739365728454917666504220401)
def q11EdgeS003G035082P02LogP3 : Rat := ((222528139779548821503029381257692962036422129765410505161 : Rat) / 1053381893202710851025200728619127102472209033727293673413640649)
def q11EdgeS003G035082P02LogP4 : Rat := ((1348486438822209430475144841112558775709487308164416549937252363219935059681 : Rat) / 1071801758397866524516667095828253966029934188144239765357013278948199246344784600801)
def q11EdgeS003G035082P02LogP5 : Rat := ((8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601 : Rat) / 1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249)
def q11EdgeS003G035082P02LogP6 : Rat := ((49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921 : Rat) / 1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201)
theorem q11EdgeS003G035082P02LogH6_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 6 0 = q11EdgeS003G035082P02LogH6 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P02LogH5_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 5 1 = q11EdgeS003G035082P02LogH5 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6059846813792223321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1017486407649510441049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH6)) = q11EdgeS003G035082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 5 0 q11EdgeS003G035082P02LogH6 q11EdgeS003G035082P02LogH5 q11EdgeS003G035082P02LogH6_exact hBridge32
theorem q11EdgeS003G035082P02LogH4_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 4 2 = q11EdgeS003G035082P02LogH4 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH4 = N3.frac (11246889105468744861428) (100731154357301533663851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11192350484144614851539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6059846813792223321 : Int) * (1 : Int) * (11192350484144614851539 : Int) = (6059846813792223321 : Int) * 1017486407649510441049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH5) = N3.frac (6059846813792223321) (11192350484144614851539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11192350484144614851539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100731154357301533663851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11192350484144614851539 + (6059846813792223321 : Int) * 9) * (100731154357301533663851 : Int) = (11246889105468744861428 : Int) * 9 * 11192350484144614851539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH5)) = N3.frac (11246889105468744861428) (100731154357301533663851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100731154357301533663851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100731154357301533663851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11246889105468744861428 : Int) * 100731154357301533663851 = (11246889105468744861428 : Int) * 100731154357301533663851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH5)) = q11EdgeS003G035082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 4 1 q11EdgeS003G035082P02LogH5 q11EdgeS003G035082P02LogH4 q11EdgeS003G035082P02LogH5_exact hBridge32
theorem q11EdgeS003G035082P02LogH3_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 3 3 = q11EdgeS003G035082P02LogH3 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH3 = N3.frac (11441073484575001432556770151340276349172935) (79716451410865941931161091028660320824970877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P02LogH4 = N3.frac (11246889105468744861428) (100731154357301533663851) := rfl
  have hInt19 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100731154357301533663851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11388064487266563133023013004094331546424411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6059846813792223321 : Int) * (11246889105468744861428 : Int) * (11388064487266563133023013004094331546424411 : Int) = (7572713901205471361965306749420686106932 : Int) * 1017486407649510441049 * 100731154357301533663851 := rfl
  have hBridge23 : ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH4) = N3.frac (7572713901205471361965306749420686106932) (11388064487266563133023013004094331546424411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11388064487266563133023013004094331546424411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79716451410865941931161091028660320824970877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11388064487266563133023013004094331546424411 + (7572713901205471361965306749420686106932 : Int) * 7) * (79716451410865941931161091028660320824970877 : Int) = (11441073484575001432556770151340276349172935 : Int) * 7 * 11388064487266563133023013004094331546424411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH4)) = N3.frac (11441073484575001432556770151340276349172935) (79716451410865941931161091028660320824970877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79716451410865941931161091028660320824970877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79716451410865941931161091028660320824970877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11441073484575001432556770151340276349172935 : Int) * 79716451410865941931161091028660320824970877 = (11441073484575001432556770151340276349172935 : Int) * 79716451410865941931161091028660320824970877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH4)) = q11EdgeS003G035082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 3 2 q11EdgeS003G035082P02LogH4 q11EdgeS003G035082P02LogH3 q11EdgeS003G035082P02LogH4_exact hBridge32
theorem q11EdgeS003G035082P02LogH2_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 2 4 = q11EdgeS003G035082P02LogH2 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH2 = N3.frac (81457061540118058090551979243431050806777112355381641318695415648) (405552028883043677644702280518363934451800477985008064264251649865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P02LogH3 = N3.frac (11441073484575001432556770151340276349172935) (79716451410865941931161091028660320824970877) := rfl
  have hInt19 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79716451410865941931161091028660320824970877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81110405776608735528940456103672786890360095597001612852850329973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6059846813792223321 : Int) * (11441073484575001432556770151340276349172935 : Int) * (81110405776608735528940456103672786890360095597001612852850329973 : Int) = (69331152701864512322304627951652783283403351676005693169017135 : Int) * 1017486407649510441049 * 79716451410865941931161091028660320824970877 := rfl
  have hBridge23 : ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH3) = N3.frac (69331152701864512322304627951652783283403351676005693169017135) (81110405776608735528940456103672786890360095597001612852850329973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81110405776608735528940456103672786890360095597001612852850329973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405552028883043677644702280518363934451800477985008064264251649865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81110405776608735528940456103672786890360095597001612852850329973 + (69331152701864512322304627951652783283403351676005693169017135 : Int) * 5) * (405552028883043677644702280518363934451800477985008064264251649865 : Int) = (81457061540118058090551979243431050806777112355381641318695415648 : Int) * 5 * 81110405776608735528940456103672786890360095597001612852850329973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH3)) = N3.frac (81457061540118058090551979243431050806777112355381641318695415648) (405552028883043677644702280518363934451800477985008064264251649865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405552028883043677644702280518363934451800477985008064264251649865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405552028883043677644702280518363934451800477985008064264251649865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81457061540118058090551979243431050806777112355381641318695415648 : Int) * 405552028883043677644702280518363934451800477985008064264251649865 = (81457061540118058090551979243431050806777112355381641318695415648 : Int) * 405552028883043677644702280518363934451800477985008064264251649865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH3)) = q11EdgeS003G035082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 2 3 q11EdgeS003G035082P02LogH3 q11EdgeS003G035082P02LogH2 q11EdgeS003G035082P02LogH3_exact hBridge32
theorem q11EdgeS003G035082P02LogH1_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 1 5 = q11EdgeS003G035082P02LogH1 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH1 = N3.frac (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409) (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P02LogH2 = N3.frac (81457061540118058090551979243431050806777112355381641318695415648) (405552028883043677644702280518363934451800477985008064264251649865) := rfl
  have hInt19 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405552028883043677644702280518363934451800477985008064264251649865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (412643676983178611938916831893877776921524662435532309662450112395056709842742071308385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6059846813792223321 : Int) * (81457061540118058090551979243431050806777112355381641318695415648 : Int) * (412643676983178611938916831893877776921524662435532309662450112395056709842742071308385 : Int) = (493617314834761469775993979541715812136043377612767055800776107940170831396133927008 : Int) * 1017486407649510441049 * 405552028883043677644702280518363934451800477985008064264251649865 := rfl
  have hBridge23 : ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH2) = N3.frac (493617314834761469775993979541715812136043377612767055800776107940170831396133927008) (412643676983178611938916831893877776921524662435532309662450112395056709842742071308385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412643676983178611938916831893877776921524662435532309662450112395056709842742071308385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 412643676983178611938916831893877776921524662435532309662450112395056709842742071308385 + (493617314834761469775993979541715812136043377612767055800776107940170831396133927008 : Int) * 3) * (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 : Int) = (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409 : Int) * 3 * 412643676983178611938916831893877776921524662435532309662450112395056709842742071308385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH2)) = N3.frac (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409) (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409 : Int) * 1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 = (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409 : Int) * 1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH2)) = q11EdgeS003G035082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 1 4 q11EdgeS003G035082P02LogH2 q11EdgeS003G035082P02LogH1 q11EdgeS003G035082P02LogH2_exact hBridge32
theorem q11EdgeS003G035082P02LogH0_exact : hsum (q11EdgeS003G035082P02LogY ^ 2) 0 6 = q11EdgeS003G035082P02LogH0 := by
  have hBridge1 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt2 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge6 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge8 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P02LogH0 = N3.frac (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628) (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P02LogH1 = N3.frac (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409) (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155) := rfl
  have hInt19 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6059846813792223321 : Int) * (414124528927682896348244813832502924357932792568370610829852440718877222336930473089409 : Int) * (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) = (836510402378541538841723395408858813639670436263561346754487761006994610414335026674818611013503242635763 : Int) * 1017486407649510441049 * 1237931030949535835816750495681633330764573987306596928987350337185170129528226213925155 := rfl
  have hBridge23 : ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH1) = N3.frac (836510402378541538841723395408858813639670436263561346754487761006994610414335026674818611013503242635763) (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 + (836510402378541538841723395408858813639670436263561346754487761006994610414335026674818611013503242635763 : Int) * 1) * (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) = (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628 : Int) * 1 * 419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH1)) = N3.frac (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628) (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628 : Int) * 419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 = (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628 : Int) * 419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P02LogY ^ 2) * q11EdgeS003G035082P02LogH1)) = q11EdgeS003G035082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 0 5 q11EdgeS003G035082P02LogH1 q11EdgeS003G035082P02LogH0 q11EdgeS003G035082P02LogH1_exact hBridge32
theorem q11EdgeS003G035082P02LogP0_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P02LogP0 := by
  have hBridge1 : q11EdgeS003G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P02LogP1_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P02LogP1 := by
  have hBridge1 : q11EdgeS003G035082P02LogP1 = N3.frac (6059846813792223321) (1017486407649510441049) := rfl
  have hBridge2 : q11EdgeS003G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt4 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge8 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge10 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6059846813792223321 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 1 * 1017486407649510441049 := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogP0 * (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6059846813792223321 : Int) * 1017486407649510441049 = (6059846813792223321 : Int) * 1017486407649510441049 := rfl
  have hBridge19 : (q11EdgeS003G035082P02LogP0 * (q11EdgeS003G035082P02LogY ^ 2)) = q11EdgeS003G035082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 0 q11EdgeS003G035082P02LogP0 q11EdgeS003G035082P02LogP1 q11EdgeS003G035082P02LogP0_exact hBridge19
theorem q11EdgeS003G035082P02LogP2_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P02LogP2 := by
  have hBridge1 : q11EdgeS003G035082P02LogP2 = N3.frac (36721743406627760903519869736336269041) (1035278589751505739365728454917666504220401) := rfl
  have hBridge2 : q11EdgeS003G035082P02LogP1 = N3.frac (6059846813792223321) (1017486407649510441049) := rfl
  have hBridge3 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt4 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge8 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge10 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge9.trans hBridge8
  have hInt11 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035278589751505739365728454917666504220401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6059846813792223321 : Int) * (6059846813792223321 : Int) * (1035278589751505739365728454917666504220401 : Int) = (36721743406627760903519869736336269041 : Int) * 1017486407649510441049 * 1017486407649510441049 := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogP1 * (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (36721743406627760903519869736336269041) (1035278589751505739365728454917666504220401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035278589751505739365728454917666504220401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035278589751505739365728454917666504220401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36721743406627760903519869736336269041 : Int) * 1035278589751505739365728454917666504220401 = (36721743406627760903519869736336269041 : Int) * 1035278589751505739365728454917666504220401 := rfl
  have hBridge19 : (q11EdgeS003G035082P02LogP1 * (q11EdgeS003G035082P02LogY ^ 2)) = q11EdgeS003G035082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 1 q11EdgeS003G035082P02LogP1 q11EdgeS003G035082P02LogP2 q11EdgeS003G035082P02LogP1_exact hBridge19
theorem q11EdgeS003G035082P02LogP3_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P02LogP3 := by
  have hBridge1 : q11EdgeS003G035082P02LogP3 = N3.frac (222528139779548821503029381257692962036422129765410505161) (1053381893202710851025200728619127102472209033727293673413640649) := rfl
  have hBridge2 : q11EdgeS003G035082P02LogP2 = N3.frac (36721743406627760903519869736336269041) (1035278589751505739365728454917666504220401) := rfl
  have hBridge3 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt4 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge8 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge10 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge9.trans hBridge8
  have hInt11 : (1035278589751505739365728454917666504220401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1053381893202710851025200728619127102472209033727293673413640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36721743406627760903519869736336269041 : Int) * (6059846813792223321 : Int) * (1053381893202710851025200728619127102472209033727293673413640649 : Int) = (222528139779548821503029381257692962036422129765410505161 : Int) * 1035278589751505739365728454917666504220401 * 1017486407649510441049 := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogP2 * (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (222528139779548821503029381257692962036422129765410505161) (1053381893202710851025200728619127102472209033727293673413640649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1053381893202710851025200728619127102472209033727293673413640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1053381893202710851025200728619127102472209033727293673413640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222528139779548821503029381257692962036422129765410505161 : Int) * 1053381893202710851025200728619127102472209033727293673413640649 = (222528139779548821503029381257692962036422129765410505161 : Int) * 1053381893202710851025200728619127102472209033727293673413640649 := rfl
  have hBridge19 : (q11EdgeS003G035082P02LogP2 * (q11EdgeS003G035082P02LogY ^ 2)) = q11EdgeS003G035082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 2 q11EdgeS003G035082P02LogP2 q11EdgeS003G035082P02LogP3 q11EdgeS003G035082P02LogP2_exact hBridge19
theorem q11EdgeS003G035082P02LogP4_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P02LogP4 := by
  have hBridge1 : q11EdgeS003G035082P02LogP4 = N3.frac (1348486438822209430475144841112558775709487308164416549937252363219935059681) (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801) := rfl
  have hBridge2 : q11EdgeS003G035082P02LogP3 = N3.frac (222528139779548821503029381257692962036422129765410505161) (1053381893202710851025200728619127102472209033727293673413640649) := rfl
  have hBridge3 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt4 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge8 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge10 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge9.trans hBridge8
  have hInt11 : (1053381893202710851025200728619127102472209033727293673413640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222528139779548821503029381257692962036422129765410505161 : Int) * (6059846813792223321 : Int) * (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 : Int) = (1348486438822209430475144841112558775709487308164416549937252363219935059681 : Int) * 1053381893202710851025200728619127102472209033727293673413640649 * 1017486407649510441049 := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogP3 * (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (1348486438822209430475144841112558775709487308164416549937252363219935059681) (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1348486438822209430475144841112558775709487308164416549937252363219935059681 : Int) * 1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 = (1348486438822209430475144841112558775709487308164416549937252363219935059681 : Int) * 1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 := rfl
  have hBridge19 : (q11EdgeS003G035082P02LogP3 * (q11EdgeS003G035082P02LogY ^ 2)) = q11EdgeS003G035082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 3 q11EdgeS003G035082P02LogP3 q11EdgeS003G035082P02LogP4 q11EdgeS003G035082P02LogP3_exact hBridge19
theorem q11EdgeS003G035082P02LogP5_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P02LogP5 := by
  have hBridge1 : q11EdgeS003G035082P02LogP5 = N3.frac (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601) (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249) := rfl
  have hBridge2 : q11EdgeS003G035082P02LogP4 = N3.frac (1348486438822209430475144841112558775709487308164416549937252363219935059681) (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801) := rfl
  have hBridge3 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt4 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge8 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge10 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge9.trans hBridge8
  have hInt11 : (1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1348486438822209430475144841112558775709487308164416549937252363219935059681 : Int) * (6059846813792223321 : Int) * (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 : Int) = (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601 : Int) * 1071801758397866524516667095828253966029934188144239765357013278948199246344784600801 * 1017486407649510441049 := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogP4 * (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601) (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601 : Int) * 1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 = (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601 : Int) * 1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 := rfl
  have hBridge19 : (q11EdgeS003G035082P02LogP4 * (q11EdgeS003G035082P02LogY ^ 2)) = q11EdgeS003G035082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 4 q11EdgeS003G035082P02LogP4 q11EdgeS003G035082P02LogP5 q11EdgeS003G035082P02LogP4_exact hBridge19
theorem q11EdgeS003G035082P02LogP6_exact : (q11EdgeS003G035082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P02LogP6 := by
  have hBridge1 : q11EdgeS003G035082P02LogP6 = N3.frac (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921) (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201) := rfl
  have hBridge2 : q11EdgeS003G035082P02LogP5 = N3.frac (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601) (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249) := rfl
  have hBridge3 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hInt4 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge8 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge10 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge9.trans hBridge8
  have hInt11 : (1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8171621249738787695770545624697868525240527126344352676623078576453694298280067853037815020601 : Int) * (6059846813792223321 : Int) * (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 : Int) = (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921 : Int) * 1090543720864673719310133040908868033942212972973030534677639430274129956038457325975669259194160908680249 * 1017486407649510441049 := rfl
  have hBridge15 : (q11EdgeS003G035082P02LogP5 * (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921) (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921 : Int) * 1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 = (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921 : Int) * 1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 := rfl
  have hBridge19 : (q11EdgeS003G035082P02LogP5 * (q11EdgeS003G035082P02LogY ^ 2)) = q11EdgeS003G035082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02LogY ^ 2) 5 q11EdgeS003G035082P02LogP5 q11EdgeS003G035082P02LogP6 q11EdgeS003G035082P02LogP5_exact hBridge19
def q11EdgeS003G035082P02LogPositive : QI := ⟨((677101495573 : Rat) / 549755813888), ((338550747787 : Rat) / 274877906944)⟩
theorem q11EdgeS003G035082P02LogPositive_exact : logPos q11EdgeS003G035082P02LogArgument q11EdgeS003G035082P02LogK = q11EdgeS003G035082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P02LogArgument q11EdgeS003G035082P02LogK q11EdgeS003G035082P02LogDown q11EdgeS003G035082P02LogUp q11EdgeS003G035082P02LogY q11EdgeS003G035082P02LogH0 q11EdgeS003G035082P02LogP6 q11EdgeS003G035082P02LogPositive
    q11EdgeS003G035082P02LogDown_exact q11EdgeS003G035082P02LogUp_exact q11EdgeS003G035082P02LogY_exact q11EdgeS003G035082P02LogH0_exact q11EdgeS003G035082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P02LogDown = N3.frac (14718193573) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G035082P02LogUp = N3.frac (941964388673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P02LogY = N3.frac (-2461675611) (31898062757) := rfl
  have hBridge7 : q11EdgeS003G035082P02LogH0 = N3.frac (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628) (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865) := rfl
  have hBridge8 : q11EdgeS003G035082P02LogP6 = N3.frac (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921) (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (14718193573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14718193572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (31898062757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31898062756 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2461675611 : Int) * 1 < (0 : Int) * 31898062757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2461675610 rfl
  have hBridge16 : q11EdgeS003G035082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G035082P02LogY) = N3.frac (2461675611) (31898062757) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2461675611) (31898062757))
  have hInt18 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2461675611 : Int) * (420695842935277923473242944145323051881391665030880317197645668416547027685220405527307483400765453084531628 : Int) * (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) = (-1035616696202860315720806566680376996532509526545199638705388208560806806887248857446102426385451654589556230005724708 : Int) * 31898062757 * 419859332532899381934401220749914193067751994594616755850891180655540033074806070500632664789751949841895865 := rfl
  have hBridge22 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0) = N3.frac (-1035616696202860315720806566680376996532509526545199638705388208560806806887248857446102426385451654589556230005724708) (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1035616696202860315720806566680376996532509526545199638705388208560806806887248857446102426385451654589556230005724708 : Int) * (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) = (-2071233392405720631441613133360753993065019053090399277410776417121613613774497714892204852770903309179112460011449416 : Int) * 1 * 13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) = N3.frac (-2071233392405720631441613133360753993065019053090399277410776417121613613774497714892204852770903309179112460011449416) (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35394518281564842221049361529740763105068753282547663504917408607256483382708917248940682902966030241205264525520590556132393710644351157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461675611 : Int) * (49518772993746418625120987253953751979351983389705296631805491980841070610590838660357155663711456948817207635921 : Int) * (35394518281564842221049361529740763105068753282547663504917408607256483382708917248940682902966030241205264525520590556132393710644351157 : Int) = (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * 31898062757 * 1109613412927327329010225557558951889708602760040261196885242826511769389416181129151092882557840603135072216997726140505141201 := rfl
  have hBridge32 : ((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) = N3.frac (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731) (35394518281564842221049361529740763105068753282547663504917408607256483382708917248940682902966030241205264525520590556132393710644351157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (31898062757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2461675611 : Int) * (-2461675611 : Int) * (1017486407649510441049 : Int) = (6059846813792223321 : Int) * 31898062757 * 31898062757 := rfl
  have hBridge37 : (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) = N3.frac (6059846813792223321) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G035082P02LogY ^ 2) = (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogY) := pow_two q11EdgeS003G035082P02LogY
  have hBridge39 : (q11EdgeS003G035082P02LogY ^ 2) = N3.frac (6059846813792223321) (1017486407649510441049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1017486407649510441049 - (6059846813792223321 : Int) * 1) * (1017486407649510441049 : Int) = (1011426560835718217728 : Int) * 1 * 1017486407649510441049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2)) = N3.frac (1011426560835718217728) (1017486407649510441049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (35394518281564842221049361529740763105068753282547663504917408607256483382708917248940682902966030241205264525520590556132393710644351157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1017486407649510441049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (35183719044128606866089687626255524463789738212439556388735103264127262089561557292563554603208427429323960512575989492122654312868347904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1011426560835718217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * 1017486407649510441049 * (35183719044128606866089687626255524463789738212439556388735103264127262089561557292563554603208427429323960512575989492122654312868347904 : Int) = (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * 35394518281564842221049361529740763105068753282547663504917408607256483382708917248940682902966030241205264525520590556132393710644351157 * (1011426560835718217728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))) = N3.frac (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731) (35183719044128606866089687626255524463789738212439556388735103264127262089561557292563554603208427429323960512575989492122654312868347904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35183719044128606866089687626255524463789738212439556388735103264127262089561557292563554603208427429323960512575989492122654312868347904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * (17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 : Int) = (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * 1 * 35183719044128606866089687626255524463789738212439556388735103264127262089561557292563554603208427429323960512575989492122654312868347904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2)))) = N3.frac (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731) (17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G035082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G035082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G035082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G035082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((941964388673 : Int) * 17179869184 - (14718193573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS003G035082P02LogUp - q11EdgeS003G035082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (941964388672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14718193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (941964388672 : Int) = (1 : Int) * 1099511627776 * (14718193573 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G035082P02LogUp - q11EdgeS003G035082P02LogDown) / q11EdgeS003G035082P02LogDown) = N3.frac (1) (941964388672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2071233392405720631441613133360753993065019053090399277410776417121613613774497714892204852770903309179112460011449416 : Int) * 17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 - (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * 13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805) * (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) = (-1047450233384554742064993014493361670405976702002727715419510538677356412313543096945157902953896303939028022832506714843471339038663974859 : Int) * 13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 * 17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) = N3.frac (-1047450233384554742064993014493361670405976702002727715419510538677356412313543096945157902953896303939028022832506714843471339038663974859) (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G035082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1047450233384554742064993014493361670405976702002727715419510538677356412313543096945157902953896303939028022832506714843471339038663974859 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520) * (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 : Int) = (795529899080284064426725648335856836493642844556656559592503242894430007948341991579239402307757055680946155852804087072086247219582270586738521106528293 : Int) * 6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogK : Rat) * L2.lo)) = N3.frac (795529899080284064426725648335856836493642844556656559592503242894430007948341991579239402307757055680946155852804087072086247219582270586738521106528293) (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2071233392405720631441613133360753993065019053090399277410776417121613613774497714892204852770903309179112460011449416 : Int) * 17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 + (121899155765351014248056486247299814569513753094914637196036026505092542789220345830237122646689011312179795334469693222731 : Int) * 13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805) * (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) = (-1047450233384460879715053694212390666911566281145509189829627454406715464573134175687210203287607021354590072293796336401063797374882471989 : Int) * 13392699338246556252110042196698173532840167476491010052495473814928240374746019712433747149667651906519910529628799805 * 17591859522064303433044843813127762231894869106219778194367551632063631044780778646281777301604213714661980256287994746061327156434173952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) = N3.frac (-1047450233384460879715053694212390666911566281145509189829627454406715464573134175687210203287607021354590072293796336401063797374882471989) (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (941964388672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1047450233384460879715053694212390666911566281145509189829627454406715464573134175687210203287607021354590072293796336401063797374882471989 : Int) * 941964388672 + (1 : Int) * 6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520) * (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) = (-1047450233377270729007187469076461046633066449332199027166290987280031051670241532062665085916222737782770599517844453288863580602106699829 : Int) * 6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 * 941964388672 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogUp - q11EdgeS003G035082P02LogDown) / q11EdgeS003G035082P02LogDown)) = N3.frac (-1047450233377270729007187469076461046633066449332199027166290987280031051670241532062665085916222737782770599517844453288863580602106699829) (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G035082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1047450233377270729007187469076461046633066449332199027166290987280031051670241532062665085916222737782770599517844453288863580602106699829 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520) * (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 : Int) = (795529899080978722045377160219486648487847821821693816326567211610966967582451925397978512581323756207555041793059968011083275878820993481833127688259547 : Int) * 6772865915994756821722264868054188459279524605894614604831507378344497952240599778818484261117622280144862398670877977233610955227156971520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogUp - q11EdgeS003G035082P02LogDown) / q11EdgeS003G035082P02LogDown)) + ((q11EdgeS003G035082P02LogK : Rat) * L2.hi)) = N3.frac (795529899080978722045377160219486648487847821821693816326567211610966967582451925397978512581323756207555041793059968011083275878820993481833127688259547) (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1354202991146 : Int) * 645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 ≤ (795529899080284064426725648335856836493642844556656559592503242894430007948341991579239402307757055680946155852804087072086247219582270586738521106528293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271748235350668749459735008425144423153786877181198379696998550056012622159565609415484907569345555315358186170663189643685646805165940721856136628666368 rfl
  have hInt115 : (795529899080284064426725648335856836493642844556656559592503242894430007948341991579239402307757055680946155852804087072086247219582270586738521106528293 : Int) * 1099511627776 < ((1354202991146 : Int)+1) * 645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374162591904080245531783476458563430094763977110203922552099977694431594782325086043736385032966750148896421856878731708091521013586059278143863371333631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogK : Rat) * L2.lo))) = N3.frac (1354202991146) 1099511627776 := root129_rdn_cert (1354202991146 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1354202991148 : Int)-1) * 645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 < (795529899080978722045377160219486648487847821821693816326567211610966967582451925397978512581323756207555041793059968011083275878820993481833127688259547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389621537126443443721438996690599801587422747846087868678194039271787111191145782719551176288285831327767515336595606238799510343284108919510406342377471 rfl
  have hInt119 : (795529899080978722045377160219486648487847821821693816326567211610966967582451925397978512581323756207555041793059968011083275878820993481833127688259547 : Int) * 1099511627776 ≤ (1354202991148 : Int) * 645910827254748994991518484883707853248550854291402302249098527750444216941890695459221292602312305464254608027541921351777167818752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256289290128305551270079488193108051661128106445314433570904488478657105750744912739670116314026474136487092690946315112977657475467891080489593657622528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogUp - q11EdgeS003G035082P02LogDown) / q11EdgeS003G035082P02LogDown)) + ((q11EdgeS003G035082P02LogK : Rat) * L2.hi))) = N3.frac (1354202991148) 1099511627776 := root129_rup_cert (1354202991148 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G035082P02LogPositive.lo = N3.frac (677101495573) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G035082P02LogPositive.hi = N3.frac (338550747787) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1354202991146 : Int) * 549755813888 = (677101495573 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogK : Rat) * L2.lo))) = q11EdgeS003G035082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1354202991148 : Int) * 274877906944 = (338550747787 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G035082P02LogY * q11EdgeS003G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G035082P02LogY) * q11EdgeS003G035082P02LogP6) / ((1 : Rat) - (q11EdgeS003G035082P02LogY ^ 2))))) + ((q11EdgeS003G035082P02LogUp - q11EdgeS003G035082P02LogDown) / q11EdgeS003G035082P02LogDown)) + ((q11EdgeS003G035082P02LogK : Rat) * L2.hi))) = q11EdgeS003G035082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G035082P02LogValue : QI := ⟨((677101495573 : Rat) / 549755813888), ((338550747787 : Rat) / 274877906944)⟩
theorem q11EdgeS003G035082P02LogValue_exact : logI q11EdgeS003G035082P02LogArgument = q11EdgeS003G035082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P02LogArgument q11EdgeS003G035082P02LogK q11EdgeS003G035082P02LogPositive q11EdgeS003G035082P02LogValue q11EdgeS003G035082P02LogK_exact q11EdgeS003G035082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P02LogArgument = N3.frac (94270851249165576375764926459136988339682201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (94270851249165576375764926459136988339682201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94270851249165576375764926459136988339682200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P02LogPositive.lo = N3.frac (677101495573) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082P02LogPositive.hi = N3.frac (338550747787) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G035082P02LogValue.lo = N3.frac (677101495573) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082P02LogValue.hi = N3.frac (338550747787) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (677101495573 : Int) * 549755813888 = (677101495573 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082P02LogPositive.lo = q11EdgeS003G035082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (338550747787 : Int) * 274877906944 = (338550747787 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G035082P02LogPositive.hi = q11EdgeS003G035082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P02AtanMagnitude : Rat := ((9372733216937380670149 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082P02AtanReduced : Rat := ((2534309233950000000000 : Rat) / 9372733216937380670149)
def q11EdgeS003G035082P02AtanRatio : Rat := ((764503718862619329851 : Rat) / 40025242101699522680596)
def q11EdgeS003G035082P02AtanDown : Rat := ((21001265307 : Rat) / 1099511627776)
def q11EdgeS003G035082P02AtanUp : Rat := ((5250316327 : Rat) / 274877906944)
def q11EdgeS003G035082P02AtanIndex : Nat := 1
theorem q11EdgeS003G035082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P02AtanArgument = q11EdgeS003G035082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P02AtanArgument = N3.frac (9372733216937380670149) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (9372733216937380670149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9372733216937380670149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P02AtanMagnitude = N3.frac (9372733216937380670149) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9372733216937380670149 : Int) * 2534309233950000000000 = (9372733216937380670149 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P02AtanArgument = q11EdgeS003G035082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P02AtanMagnitude = q11EdgeS003G035082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P02AtanMagnitude = N3.frac (9372733216937380670149) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (9372733216937380670149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6838423982987380670148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (9372733216937380670149 : Int) = (2534309233950000000000 : Int) * 1 * (9372733216937380670149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P02AtanMagnitude) = N3.frac (2534309233950000000000) (9372733216937380670149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P02AtanReduced = N3.frac (2534309233950000000000) (9372733216937380670149) := rfl
  have hInt14 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 9372733216937380670149 = (2534309233950000000000 : Int) * 9372733216937380670149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P02AtanMagnitude) = q11EdgeS003G035082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P02AtanIndex_exact : atIdx q11EdgeS003G035082P02AtanReduced = q11EdgeS003G035082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P02AtanReduced = N3.frac (2534309233950000000000) (9372733216937380670149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9372733216937380670149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9372733216937380670148 rfl
  have hInt12 : (1 : Int) * 9372733216937380670149 ≤ (2534309233950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10901740654662619329851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9372733216937380670149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9372733216937380670148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2534309233950000000000 : Int) * 8 < (3 : Int) * 9372733216937380670149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7843725779212142010446 rfl
  have hBridge25 : q11EdgeS003G035082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082P02AtanIndex]
theorem q11EdgeS003G035082P02AtanRatio_exact : (q11EdgeS003G035082P02AtanReduced - (q11EdgeS003G035082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P02AtanReduced * ((q11EdgeS003G035082P02AtanIndex : Rat) / 4)) = q11EdgeS003G035082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P02AtanReduced = N3.frac (2534309233950000000000) (9372733216937380670149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37490932867749522680596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 4 - (1 : Int) * 9372733216937380670149) * (37490932867749522680596 : Int) = (764503718862619329851 : Int) * 9372733216937380670149 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082P02AtanReduced - ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (764503718862619329851) (37490932867749522680596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (1 : Int) * (9372733216937380670149 : Int) = (633577308487500000000 : Int) * 9372733216937380670149 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082P02AtanReduced * ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (633577308487500000000) (9372733216937380670149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9372733216937380670149 + (633577308487500000000 : Int) * 1) * (9372733216937380670149 : Int) = (10006310525424880670149 : Int) * 1 * 9372733216937380670149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P02AtanReduced * ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10006310525424880670149) (9372733216937380670149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37490932867749522680596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9372733216937380670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40025242101699522680596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10006310525424880670149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (764503718862619329851 : Int) * 9372733216937380670149 * (40025242101699522680596 : Int) = (764503718862619329851 : Int) * 37490932867749522680596 * (10006310525424880670149 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P02AtanReduced - ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P02AtanReduced * ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (764503718862619329851) (40025242101699522680596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P02AtanRatio = N3.frac (764503718862619329851) (40025242101699522680596) := rfl
  have hInt35 : (40025242101699522680596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (40025242101699522680596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (764503718862619329851 : Int) * 40025242101699522680596 = (764503718862619329851 : Int) * 40025242101699522680596 := rfl
  have hBridge38 : ((q11EdgeS003G035082P02AtanReduced - ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P02AtanReduced * ((q11EdgeS003G035082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P02AtanDown_exact : rdn q11EdgeS003G035082P02AtanRatio = q11EdgeS003G035082P02AtanDown := by
  have hBridge1 : q11EdgeS003G035082P02AtanRatio = N3.frac (764503718862619329851) (40025242101699522680596) := rfl
  have hInt2 : 0 < (40025242101699522680596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21001265307 : Int) * 40025242101699522680596 ≤ (764503718862619329851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12746103273054860658404 rfl
  have hInt4 : (764503718862619329851 : Int) * 1099511627776 < ((21001265307 : Int)+1) * 40025242101699522680596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27279138828644662022191 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P02AtanRatio) = N3.frac (21001265307) 1099511627776 := root129_rdn_cert (21001265307 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21001265307 : Int) * 1099511627776 = (21001265307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P02AtanRatio) = q11EdgeS003G035082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P02AtanUp_exact : rup q11EdgeS003G035082P02AtanRatio = q11EdgeS003G035082P02AtanUp := by
  have hBridge1 : q11EdgeS003G035082P02AtanRatio = N3.frac (764503718862619329851) (40025242101699522680596) := rfl
  have hInt2 : 0 < (40025242101699522680596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21001265308 : Int)-1) * 40025242101699522680596 < (764503718862619329851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12746103273054860658403 rfl
  have hInt4 : (764503718862619329851 : Int) * 1099511627776 ≤ (21001265308 : Int) * 40025242101699522680596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27279138828644662022192 rfl
  have hBridge5 : (rup q11EdgeS003G035082P02AtanRatio) = N3.frac (21001265308) 1099511627776 := root129_rup_cert (21001265308 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P02AtanUp = N3.frac (5250316327) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21001265308 : Int) * 274877906944 = (5250316327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P02AtanRatio) = q11EdgeS003G035082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P02AtanH0 : Rat := ((90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G035082P02AtanH1 : Rat := ((74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G035082P02AtanH2 : Rat := ((12364707368260666821911702233371407839037877924608961863297634586364541487 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G035082P02AtanH3 : Rat := ((1461087049594767900717642567442464888339999949861 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G035082P02AtanH4 : Rat := ((1208564957950951445957245 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G035082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P02AtanP1 : Rat := ((441053144495001804249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G035082P02AtanP2 : Rat := ((194527876268928940344414803921765314454001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G035082P02AtanP3 : Rat := ((85797131520345748381338647919095137381425176125021333316850249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G035082P02AtanP4 : Rat := ((37841094645699727192582215494484769979015763513982383607346908884089344848744908001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G035082P02AtanP5 : Rat := ((16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G035082P02AtanP6 : Rat := ((7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G035082P02AtanH6_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 6 0 = q11EdgeS003G035082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P02AtanH5_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 5 1 = q11EdgeS003G035082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-441053144495001804249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH6)) = q11EdgeS003G035082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P02AtanDown ^ 2) 5 0 q11EdgeS003G035082P02AtanH6 q11EdgeS003G035082P02AtanH5 q11EdgeS003G035082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d7cb84c885963e82 : q11EdgeS003G035082P02AtanH4 = N3.frac (1208564957950951445957245) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanH4_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 4 2 = q11EdgeS003G035082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH4 = N3.frac (1208564957950951445957245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7cb84c885963e82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-441053144495001804249 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-40095740408636527659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH5) = N3.frac (-40095740408636527659) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-40095740408636527659 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208564957950951445957245 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH5)) = N3.frac (1208564957950951445957245) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208564957950951445957245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208564957950951445957245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH5)) = q11EdgeS003G035082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P02AtanDown ^ 2) 4 1 q11EdgeS003G035082P02AtanH5 q11EdgeS003G035082P02AtanH4 q11EdgeS003G035082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d374ddbc6f4b5156 : q11EdgeS003G035082P02AtanH3 = N3.frac (1461087049594767900717642567442464888339999949861) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanH3_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 3 3 = q11EdgeS003G035082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH3 = N3.frac (1461087049594767900717642567442464888339999949861) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d374ddbc6f4b5156
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P02AtanH4 = N3.frac (1208564957950951445957245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7cb84c885963e82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-441053144495001804249 : Int) * (1208564957950951445957245 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-59226819447859640863180753402590187990370445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH4) = N3.frac (-59226819447859640863180753402590187990370445) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-59226819447859640863180753402590187990370445 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461087049594767900717642567442464888339999949861 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH4)) = N3.frac (1461087049594767900717642567442464888339999949861) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461087049594767900717642567442464888339999949861 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461087049594767900717642567442464888339999949861 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH4)) = q11EdgeS003G035082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P02AtanDown ^ 2) 3 2 q11EdgeS003G035082P02AtanH4 q11EdgeS003G035082P02AtanH3 q11EdgeS003G035082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a98a95e7dd8385d : q11EdgeS003G035082P02AtanH2 = N3.frac (12364707368260666821911702233371407839037877924608961863297634586364541487) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanH2_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 2 4 = q11EdgeS003G035082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH2 = N3.frac (12364707368260666821911702233371407839037877924608961863297634586364541487) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a98a95e7dd8385d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P02AtanH3 = N3.frac (1461087049594767900717642567442464888339999949861) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d374ddbc6f4b5156
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-441053144495001804249 : Int) * (1461087049594767900717642567442464888339999949861 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-644417037604697034276054365804354350901870704074168710721764536759389 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH3) = N3.frac (-644417037604697034276054365804354350901870704074168710721764536759389) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-644417037604697034276054365804354350901870704074168710721764536759389 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12364707368260666821911702233371407839037877924608961863297634586364541487 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH3)) = N3.frac (12364707368260666821911702233371407839037877924608961863297634586364541487) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12364707368260666821911702233371407839037877924608961863297634586364541487 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12364707368260666821911702233371407839037877924608961863297634586364541487 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH3)) = q11EdgeS003G035082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P02AtanDown ^ 2) 2 3 q11EdgeS003G035082P02AtanH3 q11EdgeS003G035082P02AtanH2 q11EdgeS003G035082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd1f8dbda0344446 : q11EdgeS003G035082P02AtanH1 = N3.frac (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanH1_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 1 5 = q11EdgeS003G035082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH1 = N3.frac (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd1f8dbda0344446
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P02AtanH2 = N3.frac (12364707368260666821911702233371407839037877924608961863297634586364541487) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a98a95e7dd8385d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-441053144495001804249 : Int) * (12364707368260666821911702233371407839037877924608961863297634586364541487 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-5453493065531885369640578914206426519999591732189949349317163662206382566104137977702613378263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH2) = N3.frac (-5453493065531885369640578914206426519999591732189949349317163662206382566104137977702613378263) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-5453493065531885369640578914206426519999591732189949349317163662206382566104137977702613378263 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH2)) = N3.frac (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH2)) = q11EdgeS003G035082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P02AtanDown ^ 2) 1 4 q11EdgeS003G035082P02AtanH2 q11EdgeS003G035082P02AtanH1 q11EdgeS003G035082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb70ee2cae0cd1c2 : q11EdgeS003G035082P02AtanH0 = N3.frac (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanH0_exact : hsum (-q11EdgeS003G035082P02AtanDown ^ 2) 0 6 = q11EdgeS003G035082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge8 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (-441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P02AtanH0 = N3.frac (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb70ee2cae0cd1c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P02AtanH1 = N3.frac (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd1f8dbda0344446
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-441053144495001804249 : Int) * (74743185778035257227716837979191704731534659507286277100098504782791071254624106836870565202645371 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-10988572372325516052859628164838586867046712827140610015279412256818656838362907658546703624074934696262092984235993793 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH1) = N3.frac (-10988572372325516052859628164838586867046712827140610015279412256818656838362907658546703624074934696262092984235993793) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-10988572372325516052859628164838586867046712827140610015279412256818656838362907658546703624074934696262092984235993793 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH1)) = N3.frac (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P02AtanDown ^ 2)) * q11EdgeS003G035082P02AtanH1)) = q11EdgeS003G035082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P02AtanDown ^ 2) 0 5 q11EdgeS003G035082P02AtanH1 q11EdgeS003G035082P02AtanH0 q11EdgeS003G035082P02AtanH1_exact hBridge33
theorem q11EdgeS003G035082P02AtanP0_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d656464d5de201d0 : q11EdgeS003G035082P02AtanP1 = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanP1_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP1 = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d656464d5de201d0
  have hBridge2 : q11EdgeS003G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge10 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (441053144495001804249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02AtanP0 * (q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441053144495001804249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (441053144495001804249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P02AtanP0 * (q11EdgeS003G035082P02AtanDown ^ 2)) = q11EdgeS003G035082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02AtanDown ^ 2) 0 q11EdgeS003G035082P02AtanP0 q11EdgeS003G035082P02AtanP1 q11EdgeS003G035082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3dbb3b57c11f96bb : q11EdgeS003G035082P02AtanP2 = N3.frac (194527876268928940344414803921765314454001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanP2_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP2 = N3.frac (194527876268928940344414803921765314454001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3dbb3b57c11f96bb
  have hBridge2 : q11EdgeS003G035082P02AtanP1 = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d656464d5de201d0
  have hBridge3 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge10 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441053144495001804249 : Int) * (441053144495001804249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (194527876268928940344414803921765314454001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02AtanP1 * (q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (194527876268928940344414803921765314454001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194527876268928940344414803921765314454001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (194527876268928940344414803921765314454001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P02AtanP1 * (q11EdgeS003G035082P02AtanDown ^ 2)) = q11EdgeS003G035082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02AtanDown ^ 2) 1 q11EdgeS003G035082P02AtanP1 q11EdgeS003G035082P02AtanP2 q11EdgeS003G035082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ef92a8c8f06c331 : q11EdgeS003G035082P02AtanP3 = N3.frac (85797131520345748381338647919095137381425176125021333316850249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanP3_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP3 = N3.frac (85797131520345748381338647919095137381425176125021333316850249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ef92a8c8f06c331
  have hBridge2 : q11EdgeS003G035082P02AtanP2 = N3.frac (194527876268928940344414803921765314454001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3dbb3b57c11f96bb
  have hBridge3 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge10 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194527876268928940344414803921765314454001 : Int) * (441053144495001804249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (85797131520345748381338647919095137381425176125021333316850249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02AtanP2 * (q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (85797131520345748381338647919095137381425176125021333316850249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85797131520345748381338647919095137381425176125021333316850249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (85797131520345748381338647919095137381425176125021333316850249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P02AtanP2 * (q11EdgeS003G035082P02AtanDown ^ 2)) = q11EdgeS003G035082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02AtanDown ^ 2) 2 q11EdgeS003G035082P02AtanP2 q11EdgeS003G035082P02AtanP3 q11EdgeS003G035082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a4ba24258afc48b : q11EdgeS003G035082P02AtanP4 = N3.frac (37841094645699727192582215494484769979015763513982383607346908884089344848744908001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanP4_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP4 = N3.frac (37841094645699727192582215494484769979015763513982383607346908884089344848744908001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a4ba24258afc48b
  have hBridge2 : q11EdgeS003G035082P02AtanP3 = N3.frac (85797131520345748381338647919095137381425176125021333316850249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ef92a8c8f06c331
  have hBridge3 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge10 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85797131520345748381338647919095137381425176125021333316850249 : Int) * (441053144495001804249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37841094645699727192582215494484769979015763513982383607346908884089344848744908001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02AtanP3 * (q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (37841094645699727192582215494484769979015763513982383607346908884089344848744908001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37841094645699727192582215494484769979015763513982383607346908884089344848744908001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37841094645699727192582215494484769979015763513982383607346908884089344848744908001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P02AtanP3 * (q11EdgeS003G035082P02AtanDown ^ 2)) = q11EdgeS003G035082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02AtanDown ^ 2) 3 q11EdgeS003G035082P02AtanP3 q11EdgeS003G035082P02AtanP4 q11EdgeS003G035082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b197f03b5623489b : q11EdgeS003G035082P02AtanP5 = N3.frac (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanP5_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP5 = N3.frac (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b197f03b5623489b
  have hBridge2 : q11EdgeS003G035082P02AtanP4 = N3.frac (37841094645699727192582215494484769979015763513982383607346908884089344848744908001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a4ba24258afc48b
  have hBridge3 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge10 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37841094645699727192582215494484769979015763513982383607346908884089344848744908001 : Int) * (441053144495001804249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02AtanP4 * (q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P02AtanP4 * (q11EdgeS003G035082P02AtanDown ^ 2)) = q11EdgeS003G035082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02AtanDown ^ 2) 4 q11EdgeS003G035082P02AtanP4 q11EdgeS003G035082P02AtanP5 q11EdgeS003G035082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_32269570d789ba57 : q11EdgeS003G035082P02AtanP6 = N3.frac (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanP6_exact : (q11EdgeS003G035082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P02AtanP6 = N3.frac (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_32269570d789ba57
  have hBridge2 : q11EdgeS003G035082P02AtanP5 = N3.frac (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b197f03b5623489b
  have hBridge3 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21001265307 : Int) * (21001265307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (441053144495001804249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P02AtanDown ^ 2) = (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanDown) := pow_two q11EdgeS003G035082P02AtanDown
  have hBridge10 : (q11EdgeS003G035082P02AtanDown ^ 2) = N3.frac (441053144495001804249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16689933784618840882609217991743306618401401371666971059267999886847498192116379037276888607646515896249 : Int) * (441053144495001804249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P02AtanP5 * (q11EdgeS003G035082P02AtanDown ^ 2)) = N3.frac (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P02AtanP5 * (q11EdgeS003G035082P02AtanDown ^ 2)) = q11EdgeS003G035082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P02AtanDown ^ 2) 5 q11EdgeS003G035082P02AtanP5 q11EdgeS003G035082P02AtanP6 q11EdgeS003G035082P02AtanP5_exact hBridge19
def q11EdgeS003G035082P02AtanSeries : QI := ⟨((29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927 : Rat) / (455 * 2 ^ 520)), ((29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G035082P02AtanShifted : QI := ⟨((39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951 : Rat) / (43392181396484375 * 2 ^ 520)), ((39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G035082P02AtanPositive : QI := ⟨((194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423 : Rat) / (43392181396484375 * 2 ^ 520)), ((194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G035082P02AtanValue : QI := ⟨((1436753225615 : Rat) / 1099511627776), ((1436753225617 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b15c9dc9e27c5b58 : q11EdgeS003G035082P02AtanSeries.lo = N3.frac (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0582640cf602bbb : q11EdgeS003G035082P02AtanSeries.hi = N3.frac (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanSeries_exact : atser q11EdgeS003G035082P02AtanRatio = q11EdgeS003G035082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P02AtanRatio q11EdgeS003G035082P02AtanDown q11EdgeS003G035082P02AtanUp q11EdgeS003G035082P02AtanH0 q11EdgeS003G035082P02AtanP6 q11EdgeS003G035082P02AtanSeries
    q11EdgeS003G035082P02AtanDown_exact q11EdgeS003G035082P02AtanUp_exact q11EdgeS003G035082P02AtanH0_exact q11EdgeS003G035082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P02AtanDown = N3.frac (21001265307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G035082P02AtanUp = N3.frac (5250316327) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G035082P02AtanH0 = N3.frac (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb70ee2cae0cd1c2
  have hBridge7 : q11EdgeS003G035082P02AtanP6 = N3.frac (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_32269570d789ba57
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21001265307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21001265307 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (21001265307 : Int) * (90367757160669475121904311391940577014672656036195682339057798066665848113751078904379040661180749165560348926061926274367 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (1897837243329768672771548610609286519463806481174500519770447145605281149153051923028355117015597609106951755115719040399455440485669 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanH0) = N3.frac (1897837243329768672771548610609286519463806481174500519770447145605281149153051923028355117015597609106951755115719040399455440485669) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21001265307 : Int) * (7361147777119505949093197720290357937713835489957546729732335791784259983386284438096038170177099765260618083117914291362001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) = N3.frac (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) / (13 : Rat)) = N3.frac (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((1897837243329768672771548610609286519463806481174500519770447145605281149153051923028355117015597609106951755115719040399455440485669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanH0) - ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) / (13 : Rat))) = N3.frac (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((1897837243329768672771548610609286519463806481174500519770447145605281149153051923028355117015597609106951755115719040399455440485669 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (154593417431320048681671081392825384123921640169150773037959009060073154817758771749420315557488087346045662362361095797380281379399307 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (29826477783538917239274404968668812692369409256125805113233749384594459019527627007549291380796965863047798817252401929484947021129586809608054948669858268417 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanH0) + ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) / (13 : Rat))) = N3.frac (29826477783538917239274404968668812692369409256125805113233749384594459019527627007549291380796965863047798817252401929484947021129586809608054948669858268417) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5250316327 : Int) * 1099511627776 - (21001265307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G035082P02AtanUp - q11EdgeS003G035082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((29826477783538917239274404968668812692369409256125805113233749384594459019527627007549291380796965863047798817252401929484947021129586809608054948669858268417 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanH0) + ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P02AtanUp - q11EdgeS003G035082P02AtanDown)) = N3.frac (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082P02AtanSeries.lo = N3.frac (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b15c9dc9e27c5b58
  have hBridge52 : q11EdgeS003G035082P02AtanSeries.hi = N3.frac (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0582640cf602bbb
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanH0) - ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) / (13 : Rat))) = q11EdgeS003G035082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanH0) + ((q11EdgeS003G035082P02AtanDown * q11EdgeS003G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P02AtanUp - q11EdgeS003G035082P02AtanDown)) = q11EdgeS003G035082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4523bc6ea348edfe : q11EdgeS003G035082P02AtanShifted.lo = N3.frac (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf05c9aac39b356f : q11EdgeS003G035082P02AtanShifted.hi = N3.frac (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanShifted_exact : atanS q11EdgeS003G035082P02AtanReduced = q11EdgeS003G035082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P02AtanReduced q11EdgeS003G035082P02AtanRatio q11EdgeS003G035082P02AtanIndex q11EdgeS003G035082P02AtanSeries q11EdgeS003G035082P02AtanShifted
    q11EdgeS003G035082P02AtanIndex_exact q11EdgeS003G035082P02AtanRatio_exact q11EdgeS003G035082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P02AtanSeries.lo = N3.frac (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b15c9dc9e27c5b58
  have hBridge9 : q11EdgeS003G035082P02AtanSeries.hi = N3.frac (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0582640cf602bbb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (29826477783538917239263583429448620288961692280428307336345074869782618465414969876915086259959722749025339395163377763370723824764221532902238328973300316927 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082P02AtanSeries.lo) = N3.frac (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (29826477784959312829668181433947439431925299925241417268146311258235375436157171148712284737951705139941687664130123183145187034547015638542131118484220298497 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082P02AtanSeries.hi) = N3.frac (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P02AtanShifted.lo = N3.frac (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4523bc6ea348edfe
  have hBridge21 : q11EdgeS003G035082P02AtanShifted.hi = N3.frac (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf05c9aac39b356f
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082P02AtanSeries.lo) = q11EdgeS003G035082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082P02AtanSeries.hi) = q11EdgeS003G035082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d0c78680809b90c2 : q11EdgeS003G035082P02AtanPositive.lo = N3.frac (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7731604412f6dbf : q11EdgeS003G035082P02AtanPositive.hi = N3.frac (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P02AtanPositive_exact : atanP q11EdgeS003G035082P02AtanMagnitude = q11EdgeS003G035082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P02AtanMagnitude q11EdgeS003G035082P02AtanReduced q11EdgeS003G035082P02AtanShifted q11EdgeS003G035082P02AtanPositive
    q11EdgeS003G035082P02AtanReduced_exact q11EdgeS003G035082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P02AtanMagnitude = N3.frac (9372733216937380670149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (9372733216937380670149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6838423982987380670148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P02AtanShifted.lo = N3.frac (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4523bc6ea348edfe
  have hBridge24 : q11EdgeS003G035082P02AtanShifted.hi = N3.frac (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf05c9aac39b356f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (39331418484394292841213842963649182103715808335062480427483531576521559347304493353833834870688381313940314039298506681364800480784134677738694888196697652442450608926362417 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P02AtanShifted.hi) = N3.frac (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (39331418484258833361545408730950908772714491071612320987856949483281015892941940506379132433627270255263392871403408258142341352264512075652934457474385578305266353052447951 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P02AtanShifted.lo) = N3.frac (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P02AtanPositive.lo = N3.frac (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0c78680809b90c2
  have hBridge46 : q11EdgeS003G035082P02AtanPositive.hi = N3.frac (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7731604412f6dbf
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P02AtanShifted.hi) = q11EdgeS003G035082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P02AtanShifted.lo) = q11EdgeS003G035082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P02AtanValue_exact : atanI q11EdgeS003G035082P02AtanArgument = q11EdgeS003G035082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P02AtanArgument q11EdgeS003G035082P02AtanMagnitude q11EdgeS003G035082P02AtanPositive q11EdgeS003G035082P02AtanValue
    q11EdgeS003G035082P02AtanMagnitude_exact q11EdgeS003G035082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P02AtanArgument = N3.frac (9372733216937380670149) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (9372733216937380670149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9372733216937380670149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P02AtanPositive.lo = N3.frac (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0c78680809b90c2
  have hBridge10 : q11EdgeS003G035082P02AtanPositive.hi = N3.frac (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7731604412f6dbf
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1436753225615 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6512580282785081634100028276871241953012566227569687723047801984025022830427276621517869427384979414003302605555473596290989629200135249389658909440240130029870678433333248 rfl
  have hInt13 : (194621843924297595340331294691556862915773412007684252480473865662595785644460169803828851469714521226329148849568696292475898665273765275868413919668099763148306156044809423 : Int) * 1099511627776 < ((1436753225615 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142426692376489373451500102928784519472844646867389760198441955264349064905985415625670919773443659736362041522248509634628395543637650134536789095876367869970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P02AtanPositive.lo) = N3.frac (1436753225615) 1099511627776 := root129_rdn_cert (1436753225615 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1436753225617 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6512581430243037114641713576561477262298686757450390270710212185020899073112719055316282337597987330916753408094091860913039745301438221823401524357433798114314428721659903 rfl
  have hInt17 : (194621843924433054820744425287551508522202729927162690727229733821311126338430171437525424345457695746242013963467937911450184514432407794108771276254600764205122651945306929 : Int) * 1099511627776 ≤ (1436753225617 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142426691229031417970958417629094284163558526337509057650779545063353188663299973191872506863230651819448590719709891370006345427536347162103046480959174201885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS003G035082P02AtanPositive.hi) = N3.frac (1436753225617) 1099511627776 := root129_rup_cert (1436753225617 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P02AtanValue.lo = N3.frac (1436753225615) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082P02AtanValue.hi = N3.frac (1436753225617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1436753225615 : Int) * 1099511627776 = (1436753225615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P02AtanPositive.lo) = q11EdgeS003G035082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1436753225617 : Int) * 1099511627776 = (1436753225617 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P02AtanPositive.hi) = q11EdgeS003G035082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P02 : EV := ⟨⟨((-30311107195 : Rat) / 549755813888), ((-30311107193 : Rat) / 549755813888)⟩, ⟨((677101495573 : Rat) / 1099511627776), ((338550747787 : Rat) / 549755813888)⟩, ⟨((1436753225615 : Rat) / 1099511627776), ((1436753225617 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082P02AtU_exact : edge q11EdgeS003G035082P02U q11EdgeS003G035082Y = q11EdgeS003G035082P02 := by
  refine q11Edge082_exact q11EdgeS003G035082P02U q11EdgeS003G035082Y q11EdgeS003G035082P02LogArgument q11EdgeS003G035082P02AtanArgument q11EdgeS003G035082P02LogValue q11EdgeS003G035082P02AtanValue q11EdgeS003G035082P02
    q11EdgeS003G035082P02LogArgument_exact q11EdgeS003G035082P02AtanArgument_exact q11EdgeS003G035082P02LogValue_exact q11EdgeS003G035082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P02U = N3.frac (9372733216937380670149) (5244950450726883005000) := rfl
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
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (9372733216937380670149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9372733216937380670149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P02LogValue.lo = N3.frac (677101495573) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082P02LogValue.hi = N3.frac (338550747787) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (677101495573 : Int) * (1099511627776 : Int) = (677101495573 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) = N3.frac (677101495573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (338550747787 : Int) * (549755813888 : Int) = (338550747787 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) = N3.frac (338550747787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P02AtanValue.lo = N3.frac (1436753225615) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082P02AtanValue.hi = N3.frac (1436753225617) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((677101495573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-422410132203 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) - (1 : Rat)) = N3.frac (-422410132203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9372733216937380670149 : Int) * (-422410132203 : Int) * (5766884007683180015230260346880000 : Int) = (-3959137477269968447650175825708247 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3959137477269968447650175825708247) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1436753225615 : Int) * (9010756262004968773797281792 : Int) = (5689339010286784636920703125 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.lo) = N3.frac (5689339010286784636920703125) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5766884007683180015230260346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3959137477269968447650175825708247 : Int) * 9010756262004968773797281792 + (5689339010286784636920703125 : Int) * 5766884007683180015230260346880000) * (5766884007683180015230260346880000 : Int) = (-317960510686426280020925825708247 : Int) * 5766884007683180015230260346880000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.lo)) = N3.frac (-317960510686426280020925825708247) (5766884007683180015230260346880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((338550747787 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-211205066101 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) - (1 : Rat)) = N3.frac (-211205066101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9372733216937380670149 : Int) * (-211205066101 : Int) * (2883442003841590007615130173440000 : Int) = (-1979568738630297857216619222519049 : Int) * 5244950450726883005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1979568738630297857216619222519049) (2883442003841590007615130173440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1436753225617 : Int) * (9010756262004968773797281792 : Int) = (5689339010294704353276796875 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.hi) = N3.frac (5689339010294704353276796875) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2883442003841590007615130173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1979568738630297857216619222519049 : Int) * 9010756262004968773797281792 + (5689339010294704353276796875 : Int) * 2883442003841590007615130173440000) * (2883442003841590007615130173440000 : Int) = (-158980255335992464168044222519049 : Int) * 2883442003841590007615130173440000 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.hi)) = N3.frac (-158980255335992464168044222519049) (2883442003841590007615130173440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5766884007683180015230260346880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-60622214390 : Int) * 5766884007683180015230260346880000 ≤ (-317960510686426280020925825708247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2711343826219765997043600565731328 rfl
  have hInt80 : (-317960510686426280020925825708247 : Int) * 1099511627776 < ((-60622214390 : Int)+1) * 5766884007683180015230260346880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3055540181463414018186659781148671 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.lo))) = N3.frac (-60622214390) 1099511627776 := root129_rdn_cert (-60622214390 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2883442003841590007615130173440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-60622214386 : Int)-1) * 2883442003841590007615130173440000 < (-158980255335992464168044222519049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644562950725727254920252123774975 rfl
  have hInt84 : (-158980255335992464168044222519049 : Int) * 1099511627776 ≤ (-60622214386 : Int) * 2883442003841590007615130173440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2238879053115862752694878049665024 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.hi))) = N3.frac (-60622214386) 1099511627776 := root129_rup_cert (-60622214386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P02.g.lo = N3.frac (-30311107195) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-60622214390 : Int) * 549755813888 = (-30311107195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.lo))) = q11EdgeS003G035082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P02.g.hi = N3.frac (-30311107193) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-60622214386 : Int) * 549755813888 = (-30311107193 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P02AtanValue.hi))) = q11EdgeS003G035082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P02.l.lo = N3.frac (677101495573) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (677101495573 : Int) * 1099511627776 = (677101495573 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.lo) = q11EdgeS003G035082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P02.l.hi = N3.frac (338550747787) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (338550747787 : Int) * 549755813888 = (338550747787 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P02LogValue.hi) = q11EdgeS003G035082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P02.a.lo = N3.frac (1436753225615) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1436753225615 : Int) * 1099511627776 = (1436753225615 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082P02AtanValue.lo = q11EdgeS003G035082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P02.a.hi = N3.frac (1436753225617) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1436753225617 : Int) * 1099511627776 = (1436753225617 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082P02AtanValue.hi = q11EdgeS003G035082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P02_exact : edge (q11EdgeS003G035082X - pinnedEdge 2) q11EdgeS003G035082Y = q11EdgeS003G035082P02 := by
  rw [q11EdgeS003G035082P02U_exact]
  exact q11EdgeS003G035082P02AtU_exact

end Li2Lean.P0.Q11Data
end
