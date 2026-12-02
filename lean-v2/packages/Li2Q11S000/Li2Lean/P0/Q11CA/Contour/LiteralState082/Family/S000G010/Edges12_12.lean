/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082F03U : Rat := ((29533086340777572944421 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082F03LogArgument : Rat := ((872211692124963444304793948302175543555025241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082F03AtanArgument : Rat := ((29533086340777572944421 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082F03U_exact : q11EdgeS000G010082X + frequencyEdge 3 = q11EdgeS000G010082F03U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 2 + (7 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (29533086340777572944421 : Int) * 5000324300190331645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G010082X + frequencyEdge 3) = N3.frac (29533086340777572944421) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082F03U = N3.frac (29533086340777572944421) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29533086340777572944421 : Int) * 5000324300190331645000 = (29533086340777572944421 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X + frequencyEdge 3) = q11EdgeS000G010082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082F03LogArgument_exact : q11EdgeS000G010082F03U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082F03LogArgument := by
  have hBridge1 : q11EdgeS000G010082F03U = N3.frac (29533086340777572944421) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29533086340777572944421 : Int) * (29533086340777572944421 : Int) * (25003243107073929899141173135088406025000000 : Int) = (872203188811822853407071448302175543555025241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082F03U * q11EdgeS000G010082F03U) = N3.frac (872203188811822853407071448302175543555025241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03U ^ 2) = (q11EdgeS000G010082F03U * q11EdgeS000G010082F03U) := pow_two q11EdgeS000G010082F03U
  have hBridge8 : (q11EdgeS000G010082F03U ^ 2) = N3.frac (872203188811822853407071448302175543555025241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((872203188811822853407071448302175543555025241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (872211692124963444304793948302175543555025241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082F03U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (872211692124963444304793948302175543555025241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082F03LogArgument = N3.frac (872211692124963444304793948302175543555025241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872211692124963444304793948302175543555025241 : Int) * 25003243107073929899141173135088406025000000 = (872211692124963444304793948302175543555025241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082F03U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082F03AtanArgument_exact : q11EdgeS000G010082F03U / q11EdgeS000G010082Y = q11EdgeS000G010082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G010082F03U = N3.frac (29533086340777572944421) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29533086340777572944421 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (29533086340777572944421 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082F03U / q11EdgeS000G010082Y) = N3.frac (29533086340777572944421) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082F03AtanArgument = N3.frac (29533086340777572944421) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29533086340777572944421 : Int) * 92213410850000000000 = (29533086340777572944421 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082F03U / q11EdgeS000G010082Y) = q11EdgeS000G010082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082F03LogK : Int := 5
def q11EdgeS000G010082F03LogDown : Rat := ((149825391723 : Rat) / 137438953472)
def q11EdgeS000G010082F03LogUp : Rat := ((1198603133785 : Rat) / 1099511627776)
def q11EdgeS000G010082F03LogY : Rat := ((12386438251 : Rat) / 287264345195)
theorem q11EdgeS000G010082F03LogK_exact : logRed q11EdgeS000G010082F03LogArgument = q11EdgeS000G010082F03LogK := by
  have hBridge1 : q11EdgeS000G010082F03LogArgument = N3.frac (872211692124963444304793948302175543555025241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10044834640013734904393623887995338760431639 : Int) * 872211692124963444304793948302175543555025241 + (350403432905193744146697683630179645151600828 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082F03LogArgument.num = (872211692124963444304793948302175543555025241 : Int) ∧ q11EdgeS000G010082F03LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (-10044834640013734904393623887995338760431639) (350403432905193744146697683630179645151600828) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872211692124963444304793948302175543555025241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872211692124963444304793948302175543555025241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872211692124963444304793948302175543555025241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800103779426365756772517540322828992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872211692124963444304793948302175543555025241 : Int) * 1 * (800103779426365756772517540322828992800000000 : Int) = (872211692124963444304793948302175543555025241 : Int) * 25003243107073929899141173135088406025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082F03LogArgument / pow2z (5 : Int)) = N3.frac (872211692124963444304793948302175543555025241) (800103779426365756772517540322828992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800103779426365756772517540322828992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800103779426365756772517540322828992799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872211692124963444304793948302175543555025241 : Int) * 3 ≤ (4 : Int) * 800103779426365756772517540322828992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583780041330572694175688316384789340534924277 rfl
  have hBridge42 : (q11EdgeS000G010082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800103779426365756772517540322828992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800103779426365756772517540322828992799999999 rfl
  have hInt45 : (2 : Int) * 800103779426365756772517540322828992800000000 ≤ (872211692124963444304793948302175543555025241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016427517522158819369346764260868645065075723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G010082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872211692124963444304793948302175543555025241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G010082F03LogDown_exact : rdn (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK) = q11EdgeS000G010082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogArgument = N3.frac (872211692124963444304793948302175543555025241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800103779426365756772517540322828992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872211692124963444304793948302175543555025241 : Int) * 1 * (800103779426365756772517540322828992800000000 : Int) = (872211692124963444304793948302175543555025241 : Int) * 25003243107073929899141173135088406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK) = N3.frac (872211692124963444304793948302175543555025241) (800103779426365756772517540322828992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800103779426365756772517540322828992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198603133784 : Int) * 800103779426365756772517540322828992800000000 ≤ (872211692124963444304793948302175543555025241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713615110333265339948609609871015801476694016 rfl
  have hInt18 : (872211692124963444304793948302175543555025241 : Int) * 1099511627776 < ((1198603133784 : Int)+1) * 800103779426365756772517540322828992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86488669093100416823907930451813191323305983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK)) = N3.frac (1198603133784) 1099511627776 := root129_rdn_cert (1198603133784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F03LogDown = N3.frac (149825391723) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198603133784 : Int) * 137438953472 = (149825391723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK)) = q11EdgeS000G010082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F03LogUp_exact : rup (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK) = q11EdgeS000G010082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogArgument = N3.frac (872211692124963444304793948302175543555025241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800103779426365756772517540322828992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872211692124963444304793948302175543555025241 : Int) * 1 * (800103779426365756772517540322828992800000000 : Int) = (872211692124963444304793948302175543555025241 : Int) * 25003243107073929899141173135088406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK) = N3.frac (872211692124963444304793948302175543555025241) (800103779426365756772517540322828992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800103779426365756772517540322828992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198603133785 : Int)-1) * 800103779426365756772517540322828992800000000 < (872211692124963444304793948302175543555025241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713615110333265339948609609871015801476694015 rfl
  have hInt18 : (872211692124963444304793948302175543555025241 : Int) * 1099511627776 ≤ (1198603133785 : Int) * 800103779426365756772517540322828992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86488669093100416823907930451813191323305984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK)) = N3.frac (1198603133785) 1099511627776 := root129_rup_cert (1198603133785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F03LogUp = N3.frac (1198603133785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198603133785 : Int) * 1099511627776 = (1198603133785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082F03LogArgument / pow2z q11EdgeS000G010082F03LogK)) = q11EdgeS000G010082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F03LogY_exact : logCoordinate q11EdgeS000G010082F03LogDown = q11EdgeS000G010082F03LogY := by
  have hBridge1 : q11EdgeS000G010082F03LogDown = N3.frac (149825391723) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((149825391723 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (12386438251 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082F03LogDown - (1 : Rat)) = N3.frac (12386438251) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((149825391723 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (287264345195 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082F03LogDown + (1 : Rat)) = N3.frac (287264345195) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12386438251 : Int) * 137438953472 * (287264345195 : Int) = (12386438251 : Int) * 137438953472 * (287264345195 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082F03LogDown - (1 : Rat)) / (q11EdgeS000G010082F03LogDown + (1 : Rat))) = N3.frac (12386438251) (287264345195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082F03LogDown = ((q11EdgeS000G010082F03LogDown - (1 : Rat)) / (q11EdgeS000G010082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082F03LogDown = N3.frac (12386438251) (287264345195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt23 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12386438251 : Int) * 287264345195 = (12386438251 : Int) * 287264345195 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082F03LogDown = q11EdgeS000G010082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082F03LogH0 : Rat := ((241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908 : Rat) / 241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375)
def q11EdgeS000G010082F03LogH1 : Rat := ((974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533 : Rat) / 2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375)
def q11EdgeS000G010082F03LogH2 : Rat := ((7089867133304674887391091677640007310269286193761994980407849713077408 : Rat) / 35402253025768609477991220992911808944121142294486058112207902733484375)
def q11EdgeS000G010082F03LogH3 : Rat := ((61375907296681716748481107779836132908083893533 : Rat) / 429010035058001935383837122020568420430574239375)
def q11EdgeS000G010082F03LogH4 : Rat := ((82646332626940530810844 : Rat) / 742687236182809076292225)
def q11EdgeS000G010082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F03LogP1 : Rat := ((153423852545835939001 : Rat) / 82520804020312119588025)
def q11EdgeS000G010082F03LogP2 : Rat := ((23538878530006408941077776009103392878001 : Rat) / 6809683096158760879108525746358228895723400625)
def q11EdgeS000G010082F03LogP3 : Rat := ((3611425428682046709883920205811019550513980255510691670817001 : Rat) / 561940524218549356793511444331933475303510195150572350987427027515625)
def q11EdgeS000G010082F03LogP4 : Rat := ((554078802450396679471071434596191616736978463760361908265712573443239329669756001 : Rat) / 46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625)
def q11EdgeS000G010082F03LogP5 : Rat := ((85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001 : Rat) / 3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625)
def q11EdgeS000G010082F03LogP6 : Rat := ((13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001 : Rat) / 315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625)
theorem q11EdgeS000G010082F03LogH6_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 6 0 = q11EdgeS000G010082F03LogH6 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082F03LogH5_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 5 1 = q11EdgeS000G010082F03LogH5 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153423852545835939001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82520804020312119588025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH6)) = q11EdgeS000G010082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 5 0 q11EdgeS000G010082F03LogH6 q11EdgeS000G010082F03LogH5 q11EdgeS000G010082F03LogH6_exact hBridge32
theorem q11EdgeS000G010082F03LogH4_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 4 2 = q11EdgeS000G010082F03LogH4 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH4 = N3.frac (82646332626940530810844) (742687236182809076292225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153423852545835939001 : Int) * (1 : Int) * (82520804020312119588025 : Int) = (13947622958712358091 : Int) * 82520804020312119588025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH5) = N3.frac (13947622958712358091) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (742687236182809076292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82520804020312119588025 + (13947622958712358091 : Int) * 9) * (742687236182809076292225 : Int) = (82646332626940530810844 : Int) * 9 * 82520804020312119588025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH5)) = N3.frac (82646332626940530810844) (742687236182809076292225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (742687236182809076292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742687236182809076292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82646332626940530810844 : Int) * 742687236182809076292225 = (82646332626940530810844 : Int) * 742687236182809076292225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH5)) = q11EdgeS000G010082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 4 1 q11EdgeS000G010082F03LogH5 q11EdgeS000G010082F03LogH4 q11EdgeS000G010082F03LogH5_exact hBridge32
theorem q11EdgeS000G010082F03LogH3_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 3 3 = q11EdgeS000G010082F03LogH3 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH3 = N3.frac (61375907296681716748481107779836132908083893533) (429010035058001935383837122020568420430574239375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F03LogH4 = N3.frac (82646332626940530810844) (742687236182809076292225) := rfl
  have hInt19 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (742687236182809076292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61287147865428847911976731717224060061510605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153423852545835939001 : Int) * (82646332626940530810844 : Int) * (61287147865428847911976731717224060061510605625 : Int) = (12679918750409833786339437516010406653326844 : Int) * 82520804020312119588025 * 742687236182809076292225 := rfl
  have hBridge23 : ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH4) = N3.frac (12679918750409833786339437516010406653326844) (61287147865428847911976731717224060061510605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61287147865428847911976731717224060061510605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429010035058001935383837122020568420430574239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61287147865428847911976731717224060061510605625 + (12679918750409833786339437516010406653326844 : Int) * 7) * (429010035058001935383837122020568420430574239375 : Int) = (61375907296681716748481107779836132908083893533 : Int) * 7 * 61287147865428847911976731717224060061510605625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH4)) = N3.frac (61375907296681716748481107779836132908083893533) (429010035058001935383837122020568420430574239375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429010035058001935383837122020568420430574239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429010035058001935383837122020568420430574239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61375907296681716748481107779836132908083893533 : Int) * 429010035058001935383837122020568420430574239375 = (61375907296681716748481107779836132908083893533 : Int) * 429010035058001935383837122020568420430574239375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH4)) = q11EdgeS000G010082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 3 2 q11EdgeS000G010082F03LogH4 q11EdgeS000G010082F03LogH3 q11EdgeS000G010082F03LogH4_exact hBridge32
theorem q11EdgeS000G010082F03LogH2_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 2 4 = q11EdgeS000G010082F03LogH2 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH2 = N3.frac (7089867133304674887391091677640007310269286193761994980407849713077408) (35402253025768609477991220992911808944121142294486058112207902733484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F03LogH3 = N3.frac (61375907296681716748481107779836132908083893533) (429010035058001935383837122020568420430574239375) := rfl
  have hInt19 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429010035058001935383837122020568420430574239375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153423852545835939001 : Int) * (61375907296681716748481107779836132908083893533 : Int) * (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) = (9416528150952991792847479057645521445057734864783357966269166380533 : Int) * 82520804020312119588025 * 429010035058001935383837122020568420430574239375 := rfl
  have hBridge23 : ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH3) = N3.frac (9416528150952991792847479057645521445057734864783357966269166380533) (35402253025768609477991220992911808944121142294486058112207902733484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35402253025768609477991220992911808944121142294486058112207902733484375 + (9416528150952991792847479057645521445057734864783357966269166380533 : Int) * 5) * (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) = (7089867133304674887391091677640007310269286193761994980407849713077408 : Int) * 5 * 35402253025768609477991220992911808944121142294486058112207902733484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH3)) = N3.frac (7089867133304674887391091677640007310269286193761994980407849713077408) (35402253025768609477991220992911808944121142294486058112207902733484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7089867133304674887391091677640007310269286193761994980407849713077408 : Int) * 35402253025768609477991220992911808944121142294486058112207902733484375 = (7089867133304674887391091677640007310269286193761994980407849713077408 : Int) * 35402253025768609477991220992911808944121142294486058112207902733484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH3)) = q11EdgeS000G010082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 2 3 q11EdgeS000G010082F03LogH3 q11EdgeS000G010082F03LogH2 q11EdgeS000G010082F03LogH3_exact hBridge32
theorem q11EdgeS000G010082F03LogH1_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 1 5 = q11EdgeS000G010082F03LogH1 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH1 = N3.frac (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533) (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F03LogH2 = N3.frac (7089867133304674887391091677640007310269286193761994980407849713077408) (35402253025768609477991220992911808944121142294486058112207902733484375) := rfl
  have hInt19 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35402253025768609477991220992911808944121142294486058112207902733484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153423852545835939001 : Int) * (7089867133304674887391091677640007310269286193761994980407849713077408 : Int) * (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) = (1087754729629704994930892773050812651836782830982723820840920592855397955624511425079189408 : Int) * 82520804020312119588025 * 35402253025768609477991220992911808944121142294486058112207902733484375 := rfl
  have hBridge23 : ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH2) = N3.frac (1087754729629704994930892773050812651836782830982723820840920592855397955624511425079189408) (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 + (1087754729629704994930892773050812651836782830982723820840920592855397955624511425079189408 : Int) * 3) * (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) = (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533 : Int) * 3 * 2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH2)) = N3.frac (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533) (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533 : Int) * 2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 = (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533 : Int) * 2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH2)) = q11EdgeS000G010082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 1 4 q11EdgeS000G010082F03LogH2 q11EdgeS000G010082F03LogH1 q11EdgeS000G010082F03LogH2_exact hBridge32
theorem q11EdgeS000G010082F03LogH0_exact : hsum (q11EdgeS000G010082F03LogY ^ 2) 0 6 = q11EdgeS000G010082F03LogH0 := by
  have hBridge1 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt2 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge6 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge8 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F03LogH0 = N3.frac (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908) (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F03LogH1 = N3.frac (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533) (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375) := rfl
  have hInt19 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153423852545835939001 : Int) * (974895216001947428071860145751661787725962876055853966913669888143580378266128482924337392533 : Int) * (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) = (149572179867523659570283411812742076435230577713058965672189415048651020002996345458179080059966192204985980879533 : Int) * 82520804020312119588025 * 2921422383816953169230787758935832925222378279674613729278486902652174940931511914497774609375 := rfl
  have hBridge23 : ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH1) = N3.frac (149572179867523659570283411812742076435230577713058965672189415048651020002996345458179080059966192204985980879533) (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 + (149572179867523659570283411812742076435230577713058965672189415048651020002996345458179080059966192204985980879533 : Int) * 1) * (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) = (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908 : Int) * 1 * 241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH1)) = N3.frac (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908) (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908 : Int) * 241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 = (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908 : Int) * 241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F03LogY ^ 2) * q11EdgeS000G010082F03LogH1)) = q11EdgeS000G010082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 0 5 q11EdgeS000G010082F03LogH1 q11EdgeS000G010082F03LogH0 q11EdgeS000G010082F03LogH1_exact hBridge32
theorem q11EdgeS000G010082F03LogP0_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F03LogP0 := by
  have hBridge1 : q11EdgeS000G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082F03LogP1_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F03LogP1 := by
  have hBridge1 : q11EdgeS000G010082F03LogP1 = N3.frac (153423852545835939001) (82520804020312119588025) := rfl
  have hBridge2 : q11EdgeS000G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt4 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge8 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge10 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (153423852545835939001 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 1 * 82520804020312119588025 := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogP0 * (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153423852545835939001 : Int) * 82520804020312119588025 = (153423852545835939001 : Int) * 82520804020312119588025 := rfl
  have hBridge19 : (q11EdgeS000G010082F03LogP0 * (q11EdgeS000G010082F03LogY ^ 2)) = q11EdgeS000G010082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 0 q11EdgeS000G010082F03LogP0 q11EdgeS000G010082F03LogP1 q11EdgeS000G010082F03LogP0_exact hBridge19
theorem q11EdgeS000G010082F03LogP2_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F03LogP2 := by
  have hBridge1 : q11EdgeS000G010082F03LogP2 = N3.frac (23538878530006408941077776009103392878001) (6809683096158760879108525746358228895723400625) := rfl
  have hBridge2 : q11EdgeS000G010082F03LogP1 = N3.frac (153423852545835939001) (82520804020312119588025) := rfl
  have hBridge3 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt4 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge8 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge10 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge9.trans hBridge8
  have hInt11 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6809683096158760879108525746358228895723400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153423852545835939001 : Int) * (153423852545835939001 : Int) * (6809683096158760879108525746358228895723400625 : Int) = (23538878530006408941077776009103392878001 : Int) * 82520804020312119588025 * 82520804020312119588025 := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogP1 * (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (23538878530006408941077776009103392878001) (6809683096158760879108525746358228895723400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6809683096158760879108525746358228895723400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6809683096158760879108525746358228895723400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23538878530006408941077776009103392878001 : Int) * 6809683096158760879108525746358228895723400625 = (23538878530006408941077776009103392878001 : Int) * 6809683096158760879108525746358228895723400625 := rfl
  have hBridge19 : (q11EdgeS000G010082F03LogP1 * (q11EdgeS000G010082F03LogY ^ 2)) = q11EdgeS000G010082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 1 q11EdgeS000G010082F03LogP1 q11EdgeS000G010082F03LogP2 q11EdgeS000G010082F03LogP1_exact hBridge19
theorem q11EdgeS000G010082F03LogP3_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F03LogP3 := by
  have hBridge1 : q11EdgeS000G010082F03LogP3 = N3.frac (3611425428682046709883920205811019550513980255510691670817001) (561940524218549356793511444331933475303510195150572350987427027515625) := rfl
  have hBridge2 : q11EdgeS000G010082F03LogP2 = N3.frac (23538878530006408941077776009103392878001) (6809683096158760879108525746358228895723400625) := rfl
  have hBridge3 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt4 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge8 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge10 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge9.trans hBridge8
  have hInt11 : (6809683096158760879108525746358228895723400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (561940524218549356793511444331933475303510195150572350987427027515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23538878530006408941077776009103392878001 : Int) * (153423852545835939001 : Int) * (561940524218549356793511444331933475303510195150572350987427027515625 : Int) = (3611425428682046709883920205811019550513980255510691670817001 : Int) * 6809683096158760879108525746358228895723400625 * 82520804020312119588025 := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogP2 * (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (3611425428682046709883920205811019550513980255510691670817001) (561940524218549356793511444331933475303510195150572350987427027515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (561940524218549356793511444331933475303510195150572350987427027515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (561940524218549356793511444331933475303510195150572350987427027515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3611425428682046709883920205811019550513980255510691670817001 : Int) * 561940524218549356793511444331933475303510195150572350987427027515625 = (3611425428682046709883920205811019550513980255510691670817001 : Int) * 561940524218549356793511444331933475303510195150572350987427027515625 := rfl
  have hBridge19 : (q11EdgeS000G010082F03LogP2 * (q11EdgeS000G010082F03LogY ^ 2)) = q11EdgeS000G010082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 2 q11EdgeS000G010082F03LogP2 q11EdgeS000G010082F03LogP3 q11EdgeS000G010082F03LogP2_exact hBridge19
theorem q11EdgeS000G010082F03LogP4_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F03LogP4 := by
  have hBridge1 : q11EdgeS000G010082F03LogP4 = N3.frac (554078802450396679471071434596191616736978463760361908265712573443239329669756001) (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625) := rfl
  have hBridge2 : q11EdgeS000G010082F03LogP3 = N3.frac (3611425428682046709883920205811019550513980255510691670817001) (561940524218549356793511444331933475303510195150572350987427027515625) := rfl
  have hBridge3 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt4 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge8 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge10 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge9.trans hBridge8
  have hInt11 : (561940524218549356793511444331933475303510195150572350987427027515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3611425428682046709883920205811019550513980255510691670817001 : Int) * (153423852545835939001 : Int) * (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 : Int) = (554078802450396679471071434596191616736978463760361908265712573443239329669756001 : Int) * 561940524218549356793511444331933475303510195150572350987427027515625 * 82520804020312119588025 := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogP3 * (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (554078802450396679471071434596191616736978463760361908265712573443239329669756001) (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (554078802450396679471071434596191616736978463760361908265712573443239329669756001 : Int) * 46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 = (554078802450396679471071434596191616736978463760361908265712573443239329669756001 : Int) * 46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 := rfl
  have hBridge19 : (q11EdgeS000G010082F03LogP3 * (q11EdgeS000G010082F03LogY ^ 2)) = q11EdgeS000G010082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 3 q11EdgeS000G010082F03LogP3 q11EdgeS000G010082F03LogP4 q11EdgeS000G010082F03LogP3_exact hBridge19
theorem q11EdgeS000G010082F03LogP5_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F03LogP5 := by
  have hBridge1 : q11EdgeS000G010082F03LogP5 = N3.frac (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001) (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625) := rfl
  have hBridge2 : q11EdgeS000G010082F03LogP4 = N3.frac (554078802450396679471071434596191616736978463760361908265712573443239329669756001) (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625) := rfl
  have hBridge3 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt4 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge8 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge10 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge9.trans hBridge8
  have hInt11 : (46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (554078802450396679471071434596191616736978463760361908265712573443239329669756001 : Int) * (153423852545835939001 : Int) * (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 : Int) = (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001 : Int) * 46371783870110367765568059665648141670196480629755773480610903216701189538595427214250390625 * 82520804020312119588025 := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogP4 * (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001) (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001 : Int) * 3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 = (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001 : Int) * 3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 := rfl
  have hBridge19 : (q11EdgeS000G010082F03LogP4 * (q11EdgeS000G010082F03LogY ^ 2)) = q11EdgeS000G010082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 4 q11EdgeS000G010082F03LogP4 q11EdgeS000G010082F03LogP5 q11EdgeS000G010082F03LogP4_exact hBridge19
theorem q11EdgeS000G010082F03LogP6_exact : (q11EdgeS000G010082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F03LogP6 := by
  have hBridge1 : q11EdgeS000G010082F03LogP6 = N3.frac (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001) (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625) := rfl
  have hBridge2 : q11EdgeS000G010082F03LogP5 = N3.frac (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001) (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625) := rfl
  have hBridge3 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hInt4 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge8 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge10 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge9.trans hBridge8
  have hInt11 : (3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85008904485923020908522953326938478888255315131310076286347854184302127253594568859000918036389695001 : Int) * (153423852545835939001 : Int) * (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 : Int) = (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001 : Int) * 3826636888817648336230090343738887367606419970164510924811969878795719948252627397793644880553331017831070322265625 * 82520804020312119588025 := rfl
  have hBridge15 : (q11EdgeS000G010082F03LogP5 * (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001) (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001 : Int) * 315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 = (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001 : Int) * 315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 := rfl
  have hBridge19 : (q11EdgeS000G010082F03LogP5 * (q11EdgeS000G010082F03LogY ^ 2)) = q11EdgeS000G010082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03LogY ^ 2) 5 q11EdgeS000G010082F03LogP5 q11EdgeS000G010082F03LogP6 q11EdgeS000G010082F03LogP5_exact hBridge19
def q11EdgeS000G010082F03LogPositive : QI := ⟨((976373642689 : Rat) / 274877906944), ((1952747285379 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082F03LogPositive_exact : logPos q11EdgeS000G010082F03LogArgument q11EdgeS000G010082F03LogK = q11EdgeS000G010082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082F03LogArgument q11EdgeS000G010082F03LogK q11EdgeS000G010082F03LogDown q11EdgeS000G010082F03LogUp q11EdgeS000G010082F03LogY q11EdgeS000G010082F03LogH0 q11EdgeS000G010082F03LogP6 q11EdgeS000G010082F03LogPositive
    q11EdgeS000G010082F03LogDown_exact q11EdgeS000G010082F03LogUp_exact q11EdgeS000G010082F03LogY_exact q11EdgeS000G010082F03LogH0_exact q11EdgeS000G010082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03LogDown = N3.frac (149825391723) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G010082F03LogUp = N3.frac (1198603133785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F03LogY = N3.frac (12386438251) (287264345195) := rfl
  have hBridge7 : q11EdgeS000G010082F03LogH0 = N3.frac (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908) (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375) := rfl
  have hBridge8 : q11EdgeS000G010082F03LogP6 = N3.frac (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001) (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (149825391723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149825391722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (287264345195 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287264345194 rfl
  have hInt15 : (0 : Int) * 287264345195 ≤ (12386438251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12386438251 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G010082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12386438251 : Int) * (241227696175379368842065975067362646235639688698077247228826291779179007759918522406457806554919820315562416283613908 : Int) * (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) = (2987951963107325418661603571439992983021708599543596405227917730328109707093680610578749544529417394594729203633340574566794908 : Int) * 287264345195 * 241078123995511845182495691655549904159204458120364188263154102364130356739915526060999627474859854123357430302734375 := rfl
  have hBridge21 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0) = N3.frac (2987951963107325418661603571439992983021708599543596405227917730328109707093680610578749544529417394594729203633340574566794908) (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2987951963107325418661603571439992983021708599543596405227917730328109707093680610578749544529417394594729203633340574566794908 : Int) * (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) = (5975903926214650837323207142879985966043417199087192810455835460656219414187361221157499089058834789189458407266681149133589816 : Int) * 1 * 69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) = N3.frac (5975903926214650837323207142879985966043417199087192810455835460656219414187361221157499089058834789189458407266681149133589816) (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90711517014860809545641720568854579478016096560340066369412567018837188158388453728723862682076974599342598418146568079112819993260535298729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12386438251 : Int) * (13042393626931304846782244433641299151227969579448932195593141905941574240650638143974750462385702447272370110830830634001 : Int) * (90711517014860809545641720568854579478016096560340066369412567018837188158388453728723862682076974599342598418146568079112819993260535298729248046875 : Int) = (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * 287264345195 * 315777152759018056200581383010624620994799391015109045716990401659572683253718036236793833971640918314706335541846770605842850859619140625 := rfl
  have hBridge31 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) = N3.frac (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251) (90711517014860809545641720568854579478016096560340066369412567018837188158388453728723862682076974599342598418146568079112819993260535298729248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (287264345195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12386438251 : Int) * (12386438251 : Int) * (82520804020312119588025 : Int) = (153423852545835939001 : Int) * 287264345195 * 287264345195 := rfl
  have hBridge36 : (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) = N3.frac (153423852545835939001) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G010082F03LogY ^ 2) = (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogY) := pow_two q11EdgeS000G010082F03LogY
  have hBridge38 : (q11EdgeS000G010082F03LogY ^ 2) = N3.frac (153423852545835939001) (82520804020312119588025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82520804020312119588025 - (153423852545835939001 : Int) * 1) * (82520804020312119588025 : Int) = (82367380167766283649024 : Int) * 1 * 82520804020312119588025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2)) = N3.frac (82367380167766283649024) (82520804020312119588025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (90711517014860809545641720568854579478016096560340066369412567018837188158388453728723862682076974599342598418146568079112819993260535298729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82520804020312119588025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90542864872217223447980950207833669293434337111900423809941535280735022579856958527215700358355643773985356129145912381751462338298590003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82367380167766283649024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * 82520804020312119588025 * (90542864872217223447980950207833669293434337111900423809941535280735022579856958527215700358355643773985356129145912381751462338298590003200000000000 : Int) = (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * 90711517014860809545641720568854579478016096560340066369412567018837188158388453728723862682076974599342598418146568079112819993260535298729248046875 * (82367380167766283649024 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))) = N3.frac (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251) (90542864872217223447980950207833669293434337111900423809941535280735022579856958527215700358355643773985356129145912381751462338298590003200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90542864872217223447980950207833669293434337111900423809941535280735022579856958527215700358355643773985356129145912381751462338298590003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * (45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 : Int) = (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * 1 * 90542864872217223447980950207833669293434337111900423809941535280735022579856958527215700358355643773985356129145912381751462338298590003200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2)))) = N3.frac (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251) (45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G010082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G010082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G010082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G010082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198603133785 : Int) * 137438953472 - (149825391723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G010082F03LogUp - q11EdgeS000G010082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198603133784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149825391723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1198603133784 : Int) = (1 : Int) * 1099511627776 * (149825391723 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G010082F03LogUp - q11EdgeS000G010082F03LogDown) / q11EdgeS000G010082F03LogDown) = N3.frac (1) (1198603133784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6467347490872658817712925014845262092388166936564315986424395377195358755704068466229692882739688840998954009224708027267961595592756428800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5975903926214650837323207142879985966043417199087192810455835460656219414187361221157499089058834789189458407266681149133589816 : Int) * 45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 - (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * 69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125) * (6467347490872658817712925014845262092388166936564315986424395377195358755704068466229692882739688840998954009224708027267961595592756428800000000000 : Int) = (558072052762550203939470374179832170587824793050192742124124091866701653101228996828448181977512611894613491844110325941502423252296741123117245619 : Int) * 69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 * 45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) = N3.frac (558072052762550203939470374179832170587824793050192742124124091866701653101228996828448181977512611894613491844110325941502423252296741123117245619) (6467347490872658817712925014845262092388166936564315986424395377195358755704068466229692882739688840998954009224708027267961595592756428800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G010082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6467347490872658817712925014845262092388166936564315986424395377195358755704068466229692882739688840998954009224708027267961595592756428800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12631538068110661753345556669619652524195638547977179660985147221084685069734508723104868911600954767576082049267007865757737491392102400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((558072052762550203939470374179832170587824793050192742124124091866701653101228996828448181977512611894613491844110325941502423252296741123117245619 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 6467347490872658817712925014845262092388166936564315986424395377195358755704068466229692882739688840998954009224708027267961595592756428800000000000) * (12631538068110661753345556669619652524195638547977179660985147221084685069734508723104868911600954767576082049267007865757737491392102400000000000000000000 : Int) = (44867559468284473938200113510323781128271210319898301160232106281452218771344036673620715052161391730599353706563318737120439234315637930559309132540350879 : Int) * 6467347490872658817712925014845262092388166936564315986424395377195358755704068466229692882739688840998954009224708027267961595592756428800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogK : Rat) * L2.lo)) = N3.frac (44867559468284473938200113510323781128271210319898301160232106281452218771344036673620715052161391730599353706563318737120439234315637930559309132540350879) (12631538068110661753345556669619652524195638547977179660985147221084685069734508723104868911600954767576082049267007865757737491392102400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1006031831913524704977566113420374103260381523465560264554905947563722473109521761413507781759507153044281734768287915352794025981095444480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5975903926214650837323207142879985966043417199087192810455835460656219414187361221157499089058834789189458407266681149133589816 : Int) * 45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 + (161548803305220538103525286720486419020103956019950637248600306537025759345551343434088494305474201508398795756224109955092567572251 : Int) * 69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125) * (1006031831913524704977566113420374103260381523465560264554905947563722473109521761413507781759507153044281734768287915352794025981095444480000000000 : Int) = (86811208207507816681642205104442253359229933162759716335039570732626357086871467818903465887672781143095178974603895519735743893651046623265685863 : Int) * 69253149430409727325215840139340168705938875694071219036342667561009908384513588513527015613704547319139492970852840852392578125 * 45271432436108611723990475103916834646717168555950211904970767640367511289928479263607850179177821886992678064572956190875731169149295001600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) = N3.frac (86811208207507816681642205104442253359229933162759716335039570732626357086871467818903465887672781143095178974603895519735743893651046623265685863) (1006031831913524704977566113420374103260381523465560264554905947563722473109521761413507781759507153044281734768287915352794025981095444480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1006031831913524704977566113420374103260381523465560264554905947563722473109521761413507781759507153044281734768287915352794025981095444480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198603133784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9054286487221722344798095020783366929343433711190042380994153528073502257985695852721570035835564377398535612914591238175146233829859000320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((86811208207507816681642205104442253359229933162759716335039570732626357086871467818903465887672781143095178974603895519735743893651046623265685863 : Int) * 1198603133784 + (1 : Int) * 1006031831913524704977566113420374103260381523465560264554905947563722473109521761413507781759507153044281734768287915352794025981095444480000000000) * (9054286487221722344798095020783366929343433711190042380994153528073502257985695852721570035835564377398535612914591238175146233829859000320000000000 : Int) = (781300873875124382184268374365175952348361591674009005417414427053470722165943213957266229320056929606544671727427151034366706666725296089391172767 : Int) * 1006031831913524704977566113420374103260381523465560264554905947563722473109521761413507781759507153044281734768287915352794025981095444480000000000 * 1198603133784 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogUp - q11EdgeS000G010082F03LogDown) / q11EdgeS000G010082F03LogDown)) = N3.frac (781300873875124382184268374365175952348361591674009005417414427053470722165943213957266229320056929606544671727427151034366706666725296089391172767) (9054286487221722344798095020783366929343433711190042380994153528073502257985695852721570035835564377398535612914591238175146233829859000320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G010082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9054286487221722344798095020783366929343433711190042380994153528073502257985695852721570035835564377398535612914591238175146233829859000320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (88420766476774632273418896687337567669369469835840257626896030547592795488141561061734082381206683373032574344869055060304162439744716800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((781300873875124382184268374365175952348361591674009005417414427053470722165943213957266229320056929606544671727427151034366706666725296089391172767 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9054286487221722344798095020783366929343433711190042380994153528073502257985695852721570035835564377398535612914591238175146233829859000320000000000) * (88420766476774632273418896687337567669369469835840257626896030547592795488141561061734082381206683373032574344869055060304162439744716800000000000000000000 : Int) = (314072916278065088043126197726070369511662118298933186257272770015048721045201160875870457375300325631946390333881224486046746438823555501297026819086648487 : Int) * 9054286487221722344798095020783366929343433711190042380994153528073502257985695852721570035835564377398535612914591238175146233829859000320000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogUp - q11EdgeS000G010082F03LogDown) / q11EdgeS000G010082F03LogDown)) + ((q11EdgeS000G010082F03LogK : Rat) * L2.hi)) = N3.frac (314072916278065088043126197726070369511662118298933186257272770015048721045201160875870457375300325631946390333881224486046746438823555501297026819086648487) (88420766476774632273418896687337567669369469835840257626896030547592795488141561061734082381206683373032574344869055060304162439744716800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12631538068110661753345556669619652524195638547977179660985147221084685069734508723104868911600954767576082049267007865757737491392102400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905494570756 : Int) * 12631538068110661753345556669619652524195638547977179660985147221084685069734508723104868911600954767576082049267007865757737491392102400000000000000000000 ≤ (44867559468284473938200113510323781128271210319898301160232106281452218771344036673620715052161391730599353706563318737120439234315637930559309132540350879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6020569728844841007992228383311036529568399301191429194965109299127433900365177148416820018558752422723910354024122852354930824716624029423724971482415104 rfl
  have hInt114 : (44867559468284473938200113510323781128271210319898301160232106281452218771344036673620715052161391730599353706563318737120439234315637930559309132540350879 : Int) * 1099511627776 < ((3905494570756 : Int)+1) * 12631538068110661753345556669619652524195638547977179660985147221084685069734508723104868911600954767576082049267007865757737491392102400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6610968339265820745353328286308615994627239246785750466020037921957251169369331574688048893042202344852171695242885013402806666675478370576275028517584895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogK : Rat) * L2.lo))) = N3.frac (3905494570756) 1099511627776 := root129_rdn_cert (3905494570756 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (88420766476774632273418896687337567669369469835840257626896030547592795488141561061734082381206683373032574344869055060304162439744716800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905494570758 : Int)-1) * 88420766476774632273418896687337567669369469835840257626896030547592795488141561061734082381206683373032574344869055060304162439744716800000000000000000000 < (314072916278065088043126197726070369511662118298933186257272770015048721045201160875870457375300325631946390333881224486046746438823555501297026819086648487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34834717471787170815298651644859412810697571025568195948618817770964165544117222158013248782768652780156580382523538708424096208447019523088343529697574911 rfl
  have hInt118 : (314072916278065088043126197726070369511662118298933186257272770015048721045201160875870457375300325631946390333881224486046746438823555501297026819086648487 : Int) * 1099511627776 ≤ (3905494570758 : Int) * 88420766476774632273418896687337567669369469835840257626896030547592795488141561061734082381206683373032574344869055060304162439744716800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53586049004987461458120245042478154858671898810272061678277212776628629944024338903720833598438030592875993962345516351880066231297697276911656470302425088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogUp - q11EdgeS000G010082F03LogDown) / q11EdgeS000G010082F03LogDown)) + ((q11EdgeS000G010082F03LogK : Rat) * L2.hi))) = N3.frac (3905494570758) 1099511627776 := root129_rup_cert (3905494570758 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G010082F03LogPositive.lo = N3.frac (976373642689) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G010082F03LogPositive.hi = N3.frac (1952747285379) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905494570756 : Int) * 274877906944 = (976373642689 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogK : Rat) * L2.lo))) = q11EdgeS000G010082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905494570758 : Int) * 549755813888 = (1952747285379 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F03LogY * q11EdgeS000G010082F03LogP6) / ((1 : Rat) - (q11EdgeS000G010082F03LogY ^ 2))))) + ((q11EdgeS000G010082F03LogUp - q11EdgeS000G010082F03LogDown) / q11EdgeS000G010082F03LogDown)) + ((q11EdgeS000G010082F03LogK : Rat) * L2.hi))) = q11EdgeS000G010082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G010082F03LogValue : QI := ⟨((976373642689 : Rat) / 274877906944), ((1952747285379 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082F03LogValue_exact : logI q11EdgeS000G010082F03LogArgument = q11EdgeS000G010082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082F03LogArgument q11EdgeS000G010082F03LogK q11EdgeS000G010082F03LogPositive q11EdgeS000G010082F03LogValue q11EdgeS000G010082F03LogK_exact q11EdgeS000G010082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03LogArgument = N3.frac (872211692124963444304793948302175543555025241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (872211692124963444304793948302175543555025241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872211692124963444304793948302175543555025240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F03LogPositive.lo = N3.frac (976373642689) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G010082F03LogPositive.hi = N3.frac (1952747285379) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G010082F03LogValue.lo = N3.frac (976373642689) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G010082F03LogValue.hi = N3.frac (1952747285379) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976373642689 : Int) * 274877906944 = (976373642689 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G010082F03LogPositive.lo = q11EdgeS000G010082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952747285379 : Int) * 549755813888 = (1952747285379 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G010082F03LogPositive.hi = q11EdgeS000G010082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082F03AtanMagnitude : Rat := ((29533086340777572944421 : Rat) / 92213410850000000000)
def q11EdgeS000G010082F03AtanReduced : Rat := ((92213410850000000000 : Rat) / 29533086340777572944421)
def q11EdgeS000G010082F03AtanRatio : Rat := ((92213410850000000000 : Rat) / 29533086340777572944421)
def q11EdgeS000G010082F03AtanDown : Rat := ((1716544561 : Rat) / 549755813888)
def q11EdgeS000G010082F03AtanUp : Rat := ((3433089123 : Rat) / 1099511627776)
def q11EdgeS000G010082F03AtanIndex : Nat := 0
theorem q11EdgeS000G010082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082F03AtanArgument = q11EdgeS000G010082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082F03AtanArgument = N3.frac (29533086340777572944421) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (29533086340777572944421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29533086340777572944421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082F03AtanMagnitude = N3.frac (29533086340777572944421) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29533086340777572944421 : Int) * 92213410850000000000 = (29533086340777572944421 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082F03AtanArgument = q11EdgeS000G010082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082F03AtanMagnitude = q11EdgeS000G010082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G010082F03AtanMagnitude = N3.frac (29533086340777572944421) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (29533086340777572944421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29440872929927572944420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (29533086340777572944421 : Int) = (92213410850000000000 : Int) * 1 * (29533086340777572944421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082F03AtanMagnitude) = N3.frac (92213410850000000000) (29533086340777572944421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082F03AtanReduced = N3.frac (92213410850000000000) (29533086340777572944421) := rfl
  have hInt14 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 29533086340777572944421 = (92213410850000000000 : Int) * 29533086340777572944421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082F03AtanMagnitude) = q11EdgeS000G010082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082F03AtanIndex_exact : atIdx q11EdgeS000G010082F03AtanReduced = q11EdgeS000G010082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G010082F03AtanReduced = N3.frac (92213410850000000000) (29533086340777572944421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29533086340777572944421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29533086340777572944420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 29533086340777572944421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28795379053977572944420 rfl
  have hBridge13 : q11EdgeS000G010082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082F03AtanIndex]
theorem q11EdgeS000G010082F03AtanRatio_exact : (q11EdgeS000G010082F03AtanReduced - (q11EdgeS000G010082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082F03AtanReduced * ((q11EdgeS000G010082F03AtanIndex : Rat) / 4)) = q11EdgeS000G010082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G010082F03AtanReduced = N3.frac (92213410850000000000) (29533086340777572944421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 29533086340777572944421) * (29533086340777572944421 : Int) = (92213410850000000000 : Int) * 29533086340777572944421 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082F03AtanReduced - ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (29533086340777572944421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29533086340777572944421 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082F03AtanReduced * ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082F03AtanReduced * ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (29533086340777572944421 : Int) = (92213410850000000000 : Int) * 29533086340777572944421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F03AtanReduced - ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F03AtanReduced * ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (29533086340777572944421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082F03AtanRatio = N3.frac (92213410850000000000) (29533086340777572944421) := rfl
  have hInt35 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29533086340777572944421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 29533086340777572944421 = (92213410850000000000 : Int) * 29533086340777572944421 := rfl
  have hBridge38 : ((q11EdgeS000G010082F03AtanReduced - ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F03AtanReduced * ((q11EdgeS000G010082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082F03AtanDown_exact : rdn q11EdgeS000G010082F03AtanRatio = q11EdgeS000G010082F03AtanDown := by
  have hBridge1 : q11EdgeS000G010082F03AtanRatio = N3.frac (92213410850000000000) (29533086340777572944421) := rfl
  have hInt2 : 0 < (29533086340777572944421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3433089122 : Int) * 29533086340777572944421 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10850289072546754311638 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((3433089122 : Int)+1) * 29533086340777572944421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18682797268230818632782 rfl
  have hBridge5 : (rdn q11EdgeS000G010082F03AtanRatio) = N3.frac (3433089122) 1099511627776 := root129_rdn_cert (3433089122 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3433089122 : Int) * 549755813888 = (1716544561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082F03AtanRatio) = q11EdgeS000G010082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082F03AtanUp_exact : rup q11EdgeS000G010082F03AtanRatio = q11EdgeS000G010082F03AtanUp := by
  have hBridge1 : q11EdgeS000G010082F03AtanRatio = N3.frac (92213410850000000000) (29533086340777572944421) := rfl
  have hInt2 : 0 < (29533086340777572944421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3433089123 : Int)-1) * 29533086340777572944421 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10850289072546754311637 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (3433089123 : Int) * 29533086340777572944421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18682797268230818632783 rfl
  have hBridge5 : (rup q11EdgeS000G010082F03AtanRatio) = N3.frac (3433089123) 1099511627776 := root129_rup_cert (3433089123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F03AtanUp = N3.frac (3433089123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3433089123 : Int) * 1099511627776 = (3433089123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082F03AtanRatio) = q11EdgeS000G010082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082F03AtanH0 : Rat := ((8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G010082F03AtanH1 : Rat := ((9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G010082F03AtanH2 : Rat := ((19131507646565745376506437221572397735530863808849907983983973694320310117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G010082F03AtanH3 : Rat := ((9042972810521178513865540626055271574969096022399 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G010082F03AtanH4 : Rat := ((3324519485213161142297495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G010082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F03AtanP1 : Rat := ((2946525229898682721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G010082F03AtanP2 : Rat := ((8682010930429485062393366851023963841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G010082F03AtanP3 : Rat := ((25581764252766614748530805883294919635119662049835491361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G010082F03AtanP4 : Rat := ((75377313796097052912126343338998505735929845486959795646344643647675473281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G010082F03AtanP5 : Rat := ((222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G010082F03AtanP6 : Rat := ((654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G010082F03AtanH6_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 6 0 = q11EdgeS000G010082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082F03AtanH5_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 5 1 = q11EdgeS000G010082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2946525229898682721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH6)) = q11EdgeS000G010082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F03AtanDown ^ 2) 5 0 q11EdgeS000G010082F03AtanH6 q11EdgeS000G010082F03AtanH5 q11EdgeS000G010082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9de4181b3b2a8fec : q11EdgeS000G010082F03AtanH4 = N3.frac (3324519485213161142297495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanH4_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 4 2 = q11EdgeS000G010082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH4 = N3.frac (3324519485213161142297495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9de4181b3b2a8fec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2946525229898682721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2946525229898682721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH5) = N3.frac (-2946525229898682721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2946525229898682721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324519485213161142297495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH5)) = N3.frac (3324519485213161142297495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324519485213161142297495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324519485213161142297495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH5)) = q11EdgeS000G010082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F03AtanDown ^ 2) 4 1 q11EdgeS000G010082F03AtanH5 q11EdgeS000G010082F03AtanH4 q11EdgeS000G010082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f46f27546426876 : q11EdgeS000G010082F03AtanH3 = N3.frac (9042972810521178513865540626055271574969096022399) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanH3_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 3 3 = q11EdgeS000G010082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH3 = N3.frac (9042972810521178513865540626055271574969096022399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f46f27546426876
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F03AtanH4 = N3.frac (3324519485213161142297495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9de4181b3b2a8fec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2946525229898682721 : Int) * (3324519485213161142297495 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9795780540470359965610910961372735998083895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH4) = N3.frac (-9795780540470359965610910961372735998083895) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9795780540470359965610910961372735998083895 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042972810521178513865540626055271574969096022399 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH4)) = N3.frac (9042972810521178513865540626055271574969096022399) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042972810521178513865540626055271574969096022399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042972810521178513865540626055271574969096022399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH4)) = q11EdgeS000G010082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F03AtanDown ^ 2) 3 2 q11EdgeS000G010082F03AtanH4 q11EdgeS000G010082F03AtanH3 q11EdgeS000G010082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0113f6eea2d96586 : q11EdgeS000G010082F03AtanH2 = N3.frac (19131507646565745376506437221572397735530863808849907983983973694320310117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanH2_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 2 4 = q11EdgeS000G010082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH2 = N3.frac (19131507646565745376506437221572397735530863808849907983983973694320310117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0113f6eea2d96586
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F03AtanH3 = N3.frac (9042972810521178513865540626055271574969096022399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f46f27546426876
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2946525229898682721 : Int) * (9042972810521178513865540626055271574969096022399 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-26645347539488452541205731903363732722052401280709385308690810267679 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH3) = N3.frac (-26645347539488452541205731903363732722052401280709385308690810267679) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-26645347539488452541205731903363732722052401280709385308690810267679 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131507646565745376506437221572397735530863808849907983983973694320310117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH3)) = N3.frac (19131507646565745376506437221572397735530863808849907983983973694320310117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131507646565745376506437221572397735530863808849907983983973694320310117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131507646565745376506437221572397735530863808849907983983973694320310117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH3)) = q11EdgeS000G010082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F03AtanDown ^ 2) 2 3 q11EdgeS000G010082F03AtanH3 q11EdgeS000G010082F03AtanH2 q11EdgeS000G010082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5b57a48b15ab2c9 : q11EdgeS000G010082F03AtanH1 = N3.frac (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanH1_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 1 5 = q11EdgeS000G010082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH1 = N3.frac (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5b57a48b15ab2c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F03AtanH2 = N3.frac (19131507646565745376506437221572397735530863808849907983983973694320310117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0113f6eea2d96586
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2946525229898682721 : Int) * (19131507646565745376506437221572397735530863808849907983983973694320310117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-56371469966605539307714331514619707454062522216400402416354965609633469666848640334509388357 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH2) = N3.frac (-56371469966605539307714331514619707454062522216400402416354965609633469666848640334509388357) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-56371469966605539307714331514619707454062522216400402416354965609633469666848640334509388357 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH2)) = N3.frac (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH2)) = q11EdgeS000G010082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F03AtanDown ^ 2) 1 4 q11EdgeS000G010082F03AtanH2 q11EdgeS000G010082F03AtanH1 q11EdgeS000G010082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9db26ce66b5f45cc : q11EdgeS000G010082F03AtanH0 = N3.frac (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanH0_exact : hsum (-q11EdgeS000G010082F03AtanDown ^ 2) 0 6 = q11EdgeS000G010082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge8 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (-2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F03AtanH0 = N3.frac (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9db26ce66b5f45cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F03AtanH1 = N3.frac (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5b57a48b15ab2c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2946525229898682721 : Int) * (9636916388251326930266356624050644334847716731704088089007087774076045769954707507908576468782523 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-28395417276406624234600138400228838331992928315655700909782838536785100854822769932831774180709843453974816326885083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH1) = N3.frac (-28395417276406624234600138400228838331992928315655700909782838536785100854822769932831774180709843453974816326885083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-28395417276406624234600138400228838331992928315655700909782838536785100854822769932831774180709843453974816326885083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH1)) = N3.frac (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F03AtanDown ^ 2)) * q11EdgeS000G010082F03AtanH1)) = q11EdgeS000G010082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F03AtanDown ^ 2) 0 5 q11EdgeS000G010082F03AtanH1 q11EdgeS000G010082F03AtanH0 q11EdgeS000G010082F03AtanH1_exact hBridge33
theorem q11EdgeS000G010082F03AtanP0_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7de327ae58e3246 : q11EdgeS000G010082F03AtanP1 = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanP1_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP1 = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b7de327ae58e3246
  have hBridge2 : q11EdgeS000G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge10 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2946525229898682721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03AtanP0 * (q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2946525229898682721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2946525229898682721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F03AtanP0 * (q11EdgeS000G010082F03AtanDown ^ 2)) = q11EdgeS000G010082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03AtanDown ^ 2) 0 q11EdgeS000G010082F03AtanP0 q11EdgeS000G010082F03AtanP1 q11EdgeS000G010082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87737f439c85de58 : q11EdgeS000G010082F03AtanP2 = N3.frac (8682010930429485062393366851023963841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanP2_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP2 = N3.frac (8682010930429485062393366851023963841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_87737f439c85de58
  have hBridge2 : q11EdgeS000G010082F03AtanP1 = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b7de327ae58e3246
  have hBridge3 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge10 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2946525229898682721 : Int) * (2946525229898682721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8682010930429485062393366851023963841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03AtanP1 * (q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (8682010930429485062393366851023963841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8682010930429485062393366851023963841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8682010930429485062393366851023963841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F03AtanP1 * (q11EdgeS000G010082F03AtanDown ^ 2)) = q11EdgeS000G010082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03AtanDown ^ 2) 1 q11EdgeS000G010082F03AtanP1 q11EdgeS000G010082F03AtanP2 q11EdgeS000G010082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1145bc8850eb3f9d : q11EdgeS000G010082F03AtanP3 = N3.frac (25581764252766614748530805883294919635119662049835491361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanP3_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP3 = N3.frac (25581764252766614748530805883294919635119662049835491361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1145bc8850eb3f9d
  have hBridge2 : q11EdgeS000G010082F03AtanP2 = N3.frac (8682010930429485062393366851023963841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_87737f439c85de58
  have hBridge3 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge10 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8682010930429485062393366851023963841 : Int) * (2946525229898682721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (25581764252766614748530805883294919635119662049835491361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03AtanP2 * (q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (25581764252766614748530805883294919635119662049835491361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25581764252766614748530805883294919635119662049835491361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (25581764252766614748530805883294919635119662049835491361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F03AtanP2 * (q11EdgeS000G010082F03AtanDown ^ 2)) = q11EdgeS000G010082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03AtanDown ^ 2) 2 q11EdgeS000G010082F03AtanP2 q11EdgeS000G010082F03AtanP3 q11EdgeS000G010082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4c86eefed02928ca : q11EdgeS000G010082F03AtanP4 = N3.frac (75377313796097052912126343338998505735929845486959795646344643647675473281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanP4_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP4 = N3.frac (75377313796097052912126343338998505735929845486959795646344643647675473281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c86eefed02928ca
  have hBridge2 : q11EdgeS000G010082F03AtanP3 = N3.frac (25581764252766614748530805883294919635119662049835491361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1145bc8850eb3f9d
  have hBridge3 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge10 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25581764252766614748530805883294919635119662049835491361 : Int) * (2946525229898682721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (75377313796097052912126343338998505735929845486959795646344643647675473281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03AtanP3 * (q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (75377313796097052912126343338998505735929845486959795646344643647675473281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75377313796097052912126343338998505735929845486959795646344643647675473281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (75377313796097052912126343338998505735929845486959795646344643647675473281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F03AtanP3 * (q11EdgeS000G010082F03AtanDown ^ 2)) = q11EdgeS000G010082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03AtanDown ^ 2) 3 q11EdgeS000G010082F03AtanP3 q11EdgeS000G010082F03AtanP4 q11EdgeS000G010082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_559dad3449ab1ba6 : q11EdgeS000G010082F03AtanP5 = N3.frac (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanP5_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP5 = N3.frac (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_559dad3449ab1ba6
  have hBridge2 : q11EdgeS000G010082F03AtanP4 = N3.frac (75377313796097052912126343338998505735929845486959795646344643647675473281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c86eefed02928ca
  have hBridge3 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge10 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75377313796097052912126343338998505735929845486959795646344643647675473281 : Int) * (2946525229898682721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03AtanP4 * (q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F03AtanP4 * (q11EdgeS000G010082F03AtanDown ^ 2)) = q11EdgeS000G010082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03AtanDown ^ 2) 4 q11EdgeS000G010082F03AtanP4 q11EdgeS000G010082F03AtanP5 q11EdgeS000G010082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5546eb4874eae764 : q11EdgeS000G010082F03AtanP6 = N3.frac (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanP6_exact : (q11EdgeS000G010082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G010082F03AtanP6 = N3.frac (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5546eb4874eae764
  have hBridge2 : q11EdgeS000G010082F03AtanP5 = N3.frac (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_559dad3449ab1ba6
  have hBridge3 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1716544561 : Int) * (1716544561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2946525229898682721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F03AtanDown ^ 2) = (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanDown) := pow_two q11EdgeS000G010082F03AtanDown
  have hBridge10 : (q11EdgeS000G010082F03AtanDown ^ 2) = N3.frac (2946525229898682721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222101156862190017602075529375025872871889904051098369387969453305951327284050266002131877601 : Int) * (2946525229898682721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F03AtanP5 * (q11EdgeS000G010082F03AtanDown ^ 2)) = N3.frac (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F03AtanP5 * (q11EdgeS000G010082F03AtanDown ^ 2)) = q11EdgeS000G010082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F03AtanDown ^ 2) 5 q11EdgeS000G010082F03AtanP5 q11EdgeS000G010082F03AtanP6 q11EdgeS000G010082F03AtanP5_exact hBridge19
def q11EdgeS000G010082F03AtanSeries : QI := ⟨((58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Rat) / (45045 * 2 ^ 507)), ((58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G010082F03AtanShifted : QI := ⟨((58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Rat) / (45045 * 2 ^ 507)), ((58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G010082F03AtanPositive : QI := ⟨((564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G010082F03AtanValue : QI := ⟨((430918937053 : Rat) / 274877906944), ((861837874107 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_49434d148ba9126c : q11EdgeS000G010082F03AtanSeries.lo = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_773977d1fce6839f : q11EdgeS000G010082F03AtanSeries.hi = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanSeries_exact : atser q11EdgeS000G010082F03AtanRatio = q11EdgeS000G010082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082F03AtanRatio q11EdgeS000G010082F03AtanDown q11EdgeS000G010082F03AtanUp q11EdgeS000G010082F03AtanH0 q11EdgeS000G010082F03AtanP6 q11EdgeS000G010082F03AtanSeries
    q11EdgeS000G010082F03AtanDown_exact q11EdgeS000G010082F03AtanUp_exact q11EdgeS000G010082F03AtanH0_exact q11EdgeS000G010082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03AtanDown = N3.frac (1716544561) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082F03AtanUp = N3.frac (3433089123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F03AtanH0 = N3.frac (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9db26ce66b5f45cc
  have hBridge7 : q11EdgeS000G010082F03AtanP6 = N3.frac (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5546eb4874eae764
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1716544561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1716544561 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1716544561 : Int) * (8737760498695163303490765332469447568576150987690101797383303762486994474946366602417294852909098182661823848314112631077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (14998755259355830165613865545177786922514066492234222193834634105707886199206236358091456932094407512863138229163679056416623922197 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanH0) = N3.frac (14998755259355830165613865545177786922514066492234222193834634105707886199206236358091456932094407512863138229163679056416623922197) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1716544561 : Int) * (654426662284127835042630377104715468931033968074860753947483288887566534650364942376634378088056163192305632321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) = N3.frac (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) / (13 : Rat)) = N3.frac (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((14998755259355830165613865545177786922514066492234222193834634105707886199206236358091456932094407512863138229163679056416623922197 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanH0) - ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) / (13 : Rat))) = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((14998755259355830165613865545177786922514066492234222193834634105707886199206236358091456932094407512863138229163679056416623922197 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1123352527717203471871132376952478265646130842005149868020911719178344075579701978501690155192670385990280630210278356081 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (58930243109126925126719175783994476817748628990084302176804998811751630483348394672354518414205041232981702055731504488553075395981810304664535232521833849 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanH0) + ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) / (13 : Rat))) = N3.frac (58930243109126925126719175783994476817748628990084302176804998811751630483348394672354518414205041232981702055731504488553075395981810304664535232521833849) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3433089123 : Int) * 549755813888 - (1716544561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G010082F03AtanUp - q11EdgeS000G010082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((58930243109126925126719175783994476817748628990084302176804998811751630483348394672354518414205041232981702055731504488553075395981810304664535232521833849 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanH0) + ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F03AtanUp - q11EdgeS000G010082F03AtanDown)) = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082F03AtanSeries.lo = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49434d148ba9126c
  have hBridge52 : q11EdgeS000G010082F03AtanSeries.hi = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_773977d1fce6839f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanH0) - ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) / (13 : Rat))) = q11EdgeS000G010082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanH0) + ((q11EdgeS000G010082F03AtanDown * q11EdgeS000G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F03AtanUp - q11EdgeS000G010082F03AtanDown)) = q11EdgeS000G010082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b2de33efeb37f658 : q11EdgeS000G010082F03AtanShifted.lo = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6838feb944bdfbe4 : q11EdgeS000G010082F03AtanShifted.hi = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanShifted_exact : atanS q11EdgeS000G010082F03AtanReduced = q11EdgeS000G010082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082F03AtanReduced q11EdgeS000G010082F03AtanRatio q11EdgeS000G010082F03AtanIndex q11EdgeS000G010082F03AtanSeries q11EdgeS000G010082F03AtanShifted
    q11EdgeS000G010082F03AtanIndex_exact q11EdgeS000G010082F03AtanRatio_exact q11EdgeS000G010082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03AtanSeries.lo = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49434d148ba9126c
  have hBridge5 : q11EdgeS000G010082F03AtanSeries.hi = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_773977d1fce6839f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082F03AtanSeries.lo) = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082F03AtanSeries.hi) = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082F03AtanShifted.lo = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2de33efeb37f658
  have hBridge17 : q11EdgeS000G010082F03AtanShifted.hi = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6838feb944bdfbe4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082F03AtanSeries.lo) = q11EdgeS000G010082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082F03AtanSeries.hi) = q11EdgeS000G010082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_33820bb1404a3f36 : q11EdgeS000G010082F03AtanPositive.lo = N3.frac (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c54d2257d1ea7268 : q11EdgeS000G010082F03AtanPositive.hi = N3.frac (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F03AtanPositive_exact : atanP q11EdgeS000G010082F03AtanMagnitude = q11EdgeS000G010082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082F03AtanMagnitude q11EdgeS000G010082F03AtanReduced q11EdgeS000G010082F03AtanShifted q11EdgeS000G010082F03AtanPositive
    q11EdgeS000G010082F03AtanReduced_exact q11EdgeS000G010082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03AtanMagnitude = N3.frac (29533086340777572944421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (29533086340777572944421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29440872929927572944420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082F03AtanShifted.lo = N3.frac (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2de33efeb37f658
  have hBridge24 : q11EdgeS000G010082F03AtanShifted.hi = N3.frac (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6838feb944bdfbe4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (58930243126292350352425214609993506018924553824367212740323507782753916280018911026741278955992051537241345102715684678050604855005913584019215507378015609 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F03AtanShifted.hi) = N3.frac (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (58930243109126925126719175783986691984731548770024235229432718137370702796613298983769133495991135308537934721020487775777590190206897659897178003514192519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F03AtanShifted.lo) = N3.frac (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082F03AtanPositive.lo = N3.frac (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33820bb1404a3f36
  have hBridge46 : q11EdgeS000G010082F03AtanPositive.hi = N3.frac (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c54d2257d1ea7268
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F03AtanShifted.hi) = q11EdgeS000G010082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F03AtanShifted.lo) = q11EdgeS000G010082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082F03AtanValue_exact : atanI q11EdgeS000G010082F03AtanArgument = q11EdgeS000G010082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082F03AtanArgument q11EdgeS000G010082F03AtanMagnitude q11EdgeS000G010082F03AtanPositive q11EdgeS000G010082F03AtanValue
    q11EdgeS000G010082F03AtanMagnitude_exact q11EdgeS000G010082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03AtanArgument = N3.frac (29533086340777572944421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (29533086340777572944421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29533086340777572944421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F03AtanPositive.lo = N3.frac (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33820bb1404a3f36
  have hBridge10 : q11EdgeS000G010082F03AtanPositive.hi = N3.frac (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c54d2257d1ea7268
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723675748212 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149910100741998873624814233889411672585625234634989910777046299855650638175579277624758944697254861392141175921783090433958467344672107030791581066292305742201263275114496 rfl
  have hInt13 : (564339202295363306427249424534944849373831738433999992015000111968196793386009201132054793054578089873613452762118077777233939951581023569814178707604391343968595452444971 : Int) * 1099511627776 < ((1723675748212 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210074957687399833735400926983633258595035509906049770478507556774941028960769758812538177638732327960548498605868138566554695060380157446960331837182894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G010082F03AtanPositive.lo) = N3.frac (1723675748212) 1099511627776 := root129_rdn_cert (1723675748212 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723675748214 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149910102721037661468710707183428248327796017643317606193152642320080513832343322400123705024154290614389367879383232954998396974469458182532223182653247210190240871350271 rfl
  have hInt17 : (564339202295690710932408305950939934303802083896536736475111995510493193831689085513073278456681361320538086307408838249873872521164451374746440364353617797926263708368597 : Int) * 1099511627776 ≤ (1723675748214 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210074955708361045891504453689616682852864726897722075062401214310511153304005714037173417311832898738300306648267996045514765430582806295219689720821952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G010082F03AtanPositive.hi) = N3.frac (1723675748214) 1099511627776 := root129_rup_cert (1723675748214 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082F03AtanValue.lo = N3.frac (430918937053) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G010082F03AtanValue.hi = N3.frac (861837874107) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723675748212 : Int) * 274877906944 = (430918937053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082F03AtanPositive.lo) = q11EdgeS000G010082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723675748214 : Int) * 549755813888 = (861837874107 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082F03AtanPositive.hi) = q11EdgeS000G010082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082F03 : EV := ⟨⟨((5071196754971 : Rat) / 1099511627776), ((2535598377489 : Rat) / 549755813888)⟩, ⟨((976373642689 : Rat) / 549755813888), ((1952747285379 : Rat) / 1099511627776)⟩, ⟨((430918937053 : Rat) / 274877906944), ((861837874107 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G010082F03AtU_exact : edge q11EdgeS000G010082F03U q11EdgeS000G010082Y = q11EdgeS000G010082F03 := by
  refine q11Edge082_exact q11EdgeS000G010082F03U q11EdgeS000G010082Y q11EdgeS000G010082F03LogArgument q11EdgeS000G010082F03AtanArgument q11EdgeS000G010082F03LogValue q11EdgeS000G010082F03AtanValue q11EdgeS000G010082F03
    q11EdgeS000G010082F03LogArgument_exact q11EdgeS000G010082F03AtanArgument_exact q11EdgeS000G010082F03LogValue_exact q11EdgeS000G010082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F03U = N3.frac (29533086340777572944421) (5000324300190331645000) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (5000324300190331645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000324300190331644999 rfl
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (29533086340777572944421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29533086340777572944421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082F03LogValue.lo = N3.frac (976373642689) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G010082F03LogValue.hi = N3.frac (1952747285379) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976373642689 : Int) * (549755813888 : Int) = (976373642689 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) = N3.frac (976373642689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952747285379 : Int) * (1099511627776 : Int) = (1952747285379 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) = N3.frac (1952747285379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082F03AtanValue.lo = N3.frac (430918937053) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G010082F03AtanValue.hi = N3.frac (861837874107) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976373642689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426617828801 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) - (1 : Rat)) = N3.frac (426617828801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29533086340777572944421 : Int) * (426617828801 : Int) * (2748957355355079806805616885760000 : Int) = (12599341172494998159623287666069221 : Int) * 5000324300190331645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) - (1 : Rat))) = N3.frac (12599341172494998159623287666069221) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (430918937053 : Int) * (2147622933871156099066888192 : Int) = (62088289039864964414140625 : Int) * 1000064860038066329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.lo) = N3.frac (62088289039864964414140625) (2147622933871156099066888192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12599341172494998159623287666069221 : Int) * 2147622933871156099066888192 + (62088289039864964414140625 : Int) * 2748957355355079806805616885760000) * (2748957355355079806805616885760000 : Int) = (12678814182466025314073387666069221 : Int) * 2748957355355079806805616885760000 * 2147622933871156099066888192 := rfl
  have hBridge57 : ((q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.lo)) = N3.frac (12678814182466025314073387666069221) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952747285379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853235657603 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) - (1 : Rat)) = N3.frac (853235657603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29533086340777572944421 : Int) * (853235657603 : Int) * (5497914710710159613611233771520000 : Int) = (25198682345019529405587352905082863 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) - (1 : Rat))) = N3.frac (25198682345019529405587352905082863) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (861837874107 : Int) * (4295245867742312198133776384 : Int) = (124176578079874012282734375 : Int) * 1000064860038066329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.hi) = N3.frac (124176578079874012282734375) (4295245867742312198133776384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25198682345019529405587352905082863 : Int) * 4295245867742312198133776384 + (124176578079874012282734375 : Int) * 5497914710710159613611233771520000) * (5497914710710159613611233771520000 : Int) = (25357628364961768141309252905082863 : Int) * 5497914710710159613611233771520000 * 4295245867742312198133776384 := rfl
  have hBridge77 : ((q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.hi)) = N3.frac (25357628364961768141309252905082863) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5071196754971 : Int) * 2748957355355079806805616885760000 ≤ (12678814182466025314073387666069221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311345160278161400495886089322496 rfl
  have hInt80 : (12678814182466025314073387666069221 : Int) * 1099511627776 < ((5071196754971 : Int)+1) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437612195076918406309730796437503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.lo))) = N3.frac (5071196754971) 1099511627776 := root129_rdn_cert (5071196754971 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497914710710159613611233771520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5071196754978 : Int)-1) * 5497914710710159613611233771520000 < (25357628364961768141309252905082863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4309953327025786912538480437362687 rfl
  have hInt84 : (25357628364961768141309252905082863 : Int) * 1099511627776 ≤ (5071196754978 : Int) * 5497914710710159613611233771520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1187961383684372701072753334157312 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.hi))) = N3.frac (5071196754978) 1099511627776 := root129_rup_cert (5071196754978 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082F03.g.lo = N3.frac (5071196754971) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5071196754971 : Int) * 1099511627776 = (5071196754971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.lo))) = q11EdgeS000G010082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082F03.g.hi = N3.frac (2535598377489) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5071196754978 : Int) * 549755813888 = (2535598377489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F03AtanValue.hi))) = q11EdgeS000G010082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082F03.l.lo = N3.frac (976373642689) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976373642689 : Int) * 549755813888 = (976373642689 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.lo) = q11EdgeS000G010082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082F03.l.hi = N3.frac (1952747285379) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952747285379 : Int) * 1099511627776 = (1952747285379 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F03LogValue.hi) = q11EdgeS000G010082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082F03.a.lo = N3.frac (430918937053) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430918937053 : Int) * 274877906944 = (430918937053 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G010082F03AtanValue.lo = q11EdgeS000G010082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082F03.a.hi = N3.frac (861837874107) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861837874107 : Int) * 549755813888 = (861837874107 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G010082F03AtanValue.hi = q11EdgeS000G010082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082F03_exact : edge (q11EdgeS000G010082X + frequencyEdge 3) q11EdgeS000G010082Y = q11EdgeS000G010082F03 := by
  rw [q11EdgeS000G010082F03U_exact]
  exact q11EdgeS000G010082F03AtU_exact

end Li2Lean.P0.Q11Data
end
