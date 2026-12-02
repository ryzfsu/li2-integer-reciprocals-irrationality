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
def q11EdgeS000G010082F04U : Rat := ((34533410640967904589421 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082F04LogArgument : Rat := ((1192564953810855893792291324973102234585115241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082F04AtanArgument : Rat := ((34533410640967904589421 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082F04U_exact : q11EdgeS000G010082X + frequencyEdge 4 = q11EdgeS000G010082F04U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 2 + (9 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (34533410640967904589421 : Int) * 5000324300190331645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G010082X + frequencyEdge 4) = N3.frac (34533410640967904589421) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082F04U = N3.frac (34533410640967904589421) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34533410640967904589421 : Int) * 5000324300190331645000 = (34533410640967904589421 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X + frequencyEdge 4) = q11EdgeS000G010082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082F04LogArgument_exact : q11EdgeS000G010082F04U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082F04LogArgument := by
  have hBridge1 : q11EdgeS000G010082F04U = N3.frac (34533410640967904589421) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34533410640967904589421 : Int) * (34533410640967904589421 : Int) * (25003243107073929899141173135088406025000000 : Int) = (1192556450497715302894568824973102234585115241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082F04U * q11EdgeS000G010082F04U) = N3.frac (1192556450497715302894568824973102234585115241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04U ^ 2) = (q11EdgeS000G010082F04U * q11EdgeS000G010082F04U) := pow_two q11EdgeS000G010082F04U
  have hBridge8 : (q11EdgeS000G010082F04U ^ 2) = N3.frac (1192556450497715302894568824973102234585115241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192556450497715302894568824973102234585115241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (1192564953810855893792291324973102234585115241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082F04U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (1192564953810855893792291324973102234585115241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082F04LogArgument = N3.frac (1192564953810855893792291324973102234585115241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192564953810855893792291324973102234585115241 : Int) * 25003243107073929899141173135088406025000000 = (1192564953810855893792291324973102234585115241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082F04U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082F04AtanArgument_exact : q11EdgeS000G010082F04U / q11EdgeS000G010082Y = q11EdgeS000G010082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G010082F04U = N3.frac (34533410640967904589421) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34533410640967904589421 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (34533410640967904589421 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082F04U / q11EdgeS000G010082Y) = N3.frac (34533410640967904589421) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082F04AtanArgument = N3.frac (34533410640967904589421) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34533410640967904589421 : Int) * 92213410850000000000 = (34533410640967904589421 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082F04U / q11EdgeS000G010082Y) = q11EdgeS000G010082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082F04LogK : Int := 6
def q11EdgeS000G010082F04LogDown : Rat := ((409709048785 : Rat) / 549755813888)
def q11EdgeS000G010082F04LogUp : Rat := ((819418097571 : Rat) / 1099511627776)
def q11EdgeS000G010082F04LogY : Rat := ((-140046765103 : Rat) / 959464862673)
theorem q11EdgeS000G010082F04LogK_exact : logRed q11EdgeS000G010082F04LogArgument = q11EdgeS000G010082F04LogK := by
  have hBridge1 : q11EdgeS000G010082F04LogArgument = N3.frac (1192564953810855893792291324973102234585115241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10955077539107411987726420817872224140678361 : Int) * 1192564953810855893792291324973102234585115241 + (-522517878319701686472417826496803982200088284 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082F04LogArgument.num = (1192564953810855893792291324973102234585115241 : Int) ∧ q11EdgeS000G010082F04LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (10955077539107411987726420817872224140678361) (-522517878319701686472417826496803982200088284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192564953810855893792291324973102234585115241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192564953810855893792291324973102234585115241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192564953810855893792291324973102234585115241 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1192564953810855893792291324973102234585115241 : Int) * 1 * (800103779426365756772517540322828992800000000 : Int) = (1192564953810855893792291324973102234585115241 : Int) * 25003243107073929899141173135088406025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192564953810855893792291324973102234585115241) (800103779426365756772517540322828992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800103779426365756772517540322828992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800103779426365756772517540322828992799999999 rfl
  have hInt41 : (4 : Int) * 800103779426365756772517540322828992800000000 < (1192564953810855893792291324973102234585115241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377279743727104654286803813627990732555345722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G010082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192564953810855893792291324973102234585115241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G010082F04LogDown_exact : rdn (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK) = q11EdgeS000G010082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogArgument = N3.frac (1192564953810855893792291324973102234585115241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600207558852731513545035080645657985600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192564953810855893792291324973102234585115241 : Int) * 1 * (1600207558852731513545035080645657985600000000 : Int) = (1192564953810855893792291324973102234585115241 : Int) * 25003243107073929899141173135088406025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK) = N3.frac (1192564953810855893792291324973102234585115241) (1600207558852731513545035080645657985600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600207558852731513545035080645657985600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819418097570 : Int) * 1600207558852731513545035080645657985600000000 ≤ (1192564953810855893792291324973102234585115241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945349576266276060402843523912607660456534016 rfl
  have hInt18 : (1192564953810855893792291324973102234585115241 : Int) * 1099511627776 < ((819418097570 : Int)+1) * 1600207558852731513545035080645657985600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654857982586455453142191556733050325143465983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK)) = N3.frac (819418097570) 1099511627776 := root129_rdn_cert (819418097570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F04LogDown = N3.frac (409709048785) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819418097570 : Int) * 549755813888 = (409709048785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK)) = q11EdgeS000G010082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F04LogUp_exact : rup (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK) = q11EdgeS000G010082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogArgument = N3.frac (1192564953810855893792291324973102234585115241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600207558852731513545035080645657985600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192564953810855893792291324973102234585115241 : Int) * 1 * (1600207558852731513545035080645657985600000000 : Int) = (1192564953810855893792291324973102234585115241 : Int) * 25003243107073929899141173135088406025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK) = N3.frac (1192564953810855893792291324973102234585115241) (1600207558852731513545035080645657985600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600207558852731513545035080645657985600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819418097571 : Int)-1) * 1600207558852731513545035080645657985600000000 < (1192564953810855893792291324973102234585115241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945349576266276060402843523912607660456534015 rfl
  have hInt18 : (1192564953810855893792291324973102234585115241 : Int) * 1099511627776 ≤ (819418097571 : Int) * 1600207558852731513545035080645657985600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654857982586455453142191556733050325143465984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK)) = N3.frac (819418097571) 1099511627776 := root129_rup_cert (819418097571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F04LogUp = N3.frac (819418097571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819418097571 : Int) * 1099511627776 = (819418097571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082F04LogArgument / pow2z q11EdgeS000G010082F04LogK)) = q11EdgeS000G010082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F04LogY_exact : logCoordinate q11EdgeS000G010082F04LogDown = q11EdgeS000G010082F04LogY := by
  have hBridge1 : q11EdgeS000G010082F04LogDown = N3.frac (409709048785) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409709048785 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140046765103 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082F04LogDown - (1 : Rat)) = N3.frac (-140046765103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409709048785 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959464862673 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082F04LogDown + (1 : Rat)) = N3.frac (959464862673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140046765103 : Int) * 549755813888 * (959464862673 : Int) = (-140046765103 : Int) * 549755813888 * (959464862673 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082F04LogDown - (1 : Rat)) / (q11EdgeS000G010082F04LogDown + (1 : Rat))) = N3.frac (-140046765103) (959464862673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082F04LogDown = ((q11EdgeS000G010082F04LogDown - (1 : Rat)) / (q11EdgeS000G010082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082F04LogDown = N3.frac (-140046765103) (959464862673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt23 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140046765103 : Int) * 959464862673 = (-140046765103 : Int) * 959464862673 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082F04LogDown = q11EdgeS000G010082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082F04LogH0 : Rat := ((12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348 : Rat) / 12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565)
def q11EdgeS000G010082F04LogH1 : Rat := ((4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287 : Rat) / 13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485)
def q11EdgeS000G010082F04LogH2 : Rat := ((2904791516139142515355490759198219371814272595437088229780042149565361888 : Rat) / 14302629315802726074172281357031958450939980282712069979642172181239879965)
def q11EdgeS000G010082F04LogH3 : Rat := ((3159721079026852621153430570241347901457335941117 : Rat) / 21751327595470007189336576303564821160744194972719)
def q11EdgeS000G010082F04LogH4 : Rat := ((381585885832875554191100 : Rat) / 3375433683248435411918073)
def q11EdgeS000G010082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F04LogP1 : Rat := ((19613096415814858600609 : Rat) / 920572822704118748704929)
def q11EdgeS000G010082F04LogP2 : Rat := ((384673551016049652822336583972456457775170881 : Rat) / 847454321901428851532593881957070954314708895041)
def q11EdgeS000G010082F04LogP3 : Rat := ((7544639444691657604703997277231601686847184169536352456637505666529 : Rat) / 780143417225603240409397164929015915505817106329749271616845755340357089)
def q11EdgeS000G010082F04LogP4 : Rat := ((147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161 : Rat) / 718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681)
def q11EdgeS000G010082F04LogP5 : Rat := ((2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049 : Rat) / 661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649)
def q11EdgeS000G010082F04LogP6 : Rat := ((56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841 : Rat) / 608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921)
theorem q11EdgeS000G010082F04LogH6_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 6 0 = q11EdgeS000G010082F04LogH6 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082F04LogH5_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 5 1 = q11EdgeS000G010082F04LogH5 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19613096415814858600609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920572822704118748704929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH6)) = q11EdgeS000G010082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 5 0 q11EdgeS000G010082F04LogH6 q11EdgeS000G010082F04LogH5 q11EdgeS000G010082F04LogH6_exact hBridge32
theorem q11EdgeS000G010082F04LogH4_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 4 2 = q11EdgeS000G010082F04LogH4 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH4 = N3.frac (381585885832875554191100) (3375433683248435411918073) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10126301049745306235754219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19613096415814858600609 : Int) * (1 : Int) * (10126301049745306235754219 : Int) = (19613096415814858600609 : Int) * 920572822704118748704929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH5) = N3.frac (19613096415814858600609) (10126301049745306235754219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10126301049745306235754219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3375433683248435411918073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10126301049745306235754219 + (19613096415814858600609 : Int) * 9) * (3375433683248435411918073 : Int) = (381585885832875554191100 : Int) * 9 * 10126301049745306235754219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH5)) = N3.frac (381585885832875554191100) (3375433683248435411918073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3375433683248435411918073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3375433683248435411918073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381585885832875554191100 : Int) * 3375433683248435411918073 = (381585885832875554191100 : Int) * 3375433683248435411918073 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH5)) = q11EdgeS000G010082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 4 1 q11EdgeS000G010082F04LogH5 q11EdgeS000G010082F04LogH4 q11EdgeS000G010082F04LogH5_exact hBridge32
theorem q11EdgeS000G010082F04LogH3_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 3 3 = q11EdgeS000G010082F04LogH3 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH3 = N3.frac (3159721079026852621153430570241347901457335941117) (21751327595470007189336576303564821160744194972719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F04LogH4 = N3.frac (381585885832875554191100) (3375433683248435411918073) := rfl
  have hInt19 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3375433683248435411918073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3107332513638572455619510900509260165820599281817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19613096415814858600609 : Int) * (381585885832875554191100 : Int) * (3107332513638572455619510900509260165820599281817 : Int) = (7484080769754309361988524247441105090962379900 : Int) * 920572822704118748704929 * 3375433683248435411918073 := rfl
  have hBridge23 : ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH4) = N3.frac (7484080769754309361988524247441105090962379900) (3107332513638572455619510900509260165820599281817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3107332513638572455619510900509260165820599281817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21751327595470007189336576303564821160744194972719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3107332513638572455619510900509260165820599281817 + (7484080769754309361988524247441105090962379900 : Int) * 7) * (21751327595470007189336576303564821160744194972719 : Int) = (3159721079026852621153430570241347901457335941117 : Int) * 7 * 3107332513638572455619510900509260165820599281817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH4)) = N3.frac (3159721079026852621153430570241347901457335941117) (21751327595470007189336576303564821160744194972719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21751327595470007189336576303564821160744194972719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21751327595470007189336576303564821160744194972719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3159721079026852621153430570241347901457335941117 : Int) * 21751327595470007189336576303564821160744194972719 = (3159721079026852621153430570241347901457335941117 : Int) * 21751327595470007189336576303564821160744194972719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH4)) = q11EdgeS000G010082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 3 2 q11EdgeS000G010082F04LogH4 q11EdgeS000G010082F04LogH3 q11EdgeS000G010082F04LogH4_exact hBridge32
theorem q11EdgeS000G010082F04LogH2_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 2 4 = q11EdgeS000G010082F04LogH2 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH2 = N3.frac (2904791516139142515355490759198219371814272595437088229780042149565361888) (14302629315802726074172281357031958450939980282712069979642172181239879965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F04LogH3 = N3.frac (3159721079026852621153430570241347901457335941117) (21751327595470007189336576303564821160744194972719) := rfl
  have hInt19 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21751327595470007189336576303564821160744194972719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2860525863160545214834456271406391690187996056542413995928434436247975993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19613096415814858600609 : Int) * (3159721079026852621153430570241347901457335941117 : Int) * (2860525863160545214834456271406391690187996056542413995928434436247975993 : Int) = (8853130595719460104206897558365536325255307778934846770321542663477179 : Int) * 920572822704118748704929 * 21751327595470007189336576303564821160744194972719 := rfl
  have hBridge23 : ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH3) = N3.frac (8853130595719460104206897558365536325255307778934846770321542663477179) (2860525863160545214834456271406391690187996056542413995928434436247975993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2860525863160545214834456271406391690187996056542413995928434436247975993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14302629315802726074172281357031958450939980282712069979642172181239879965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2860525863160545214834456271406391690187996056542413995928434436247975993 + (8853130595719460104206897558365536325255307778934846770321542663477179 : Int) * 5) * (14302629315802726074172281357031958450939980282712069979642172181239879965 : Int) = (2904791516139142515355490759198219371814272595437088229780042149565361888 : Int) * 5 * 2860525863160545214834456271406391690187996056542413995928434436247975993 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH3)) = N3.frac (2904791516139142515355490759198219371814272595437088229780042149565361888) (14302629315802726074172281357031958450939980282712069979642172181239879965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14302629315802726074172281357031958450939980282712069979642172181239879965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14302629315802726074172281357031958450939980282712069979642172181239879965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2904791516139142515355490759198219371814272595437088229780042149565361888 : Int) * 14302629315802726074172281357031958450939980282712069979642172181239879965 = (2904791516139142515355490759198219371814272595437088229780042149565361888 : Int) * 14302629315802726074172281357031958450939980282712069979642172181239879965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH3)) = q11EdgeS000G010082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 2 3 q11EdgeS000G010082F04LogH3 q11EdgeS000G010082F04LogH2 q11EdgeS000G010082F04LogH3_exact hBridge32
theorem q11EdgeS000G010082F04LogH1_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 1 5 = q11EdgeS000G010082F04LogH1 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH1 = N3.frac (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287) (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F04LogH2 = N3.frac (2904791516139142515355490759198219371814272595437088229780042149565361888) (14302629315802726074172281357031958450939980282712069979642172181239879965) := rfl
  have hInt19 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14302629315802726074172281357031958450939980282712069979642172181239879965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19613096415814858600609 : Int) * (2904791516139142515355490759198219371814272595437088229780042149565361888 : Int) * (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) = (56971956073878025058994895368388016129918753919561073742108765035805523239582298585634342189792 : Int) * 920572822704118748704929 * 14302629315802726074172281357031958450939980282712069979642172181239879965 := rfl
  have hBridge23 : ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH2) = N3.frac (56971956073878025058994895368388016129918753919561073742108765035805523239582298585634342189792) (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 + (56971956073878025058994895368388016129918753919561073742108765035805523239582298585634342189792 : Int) * 3) * (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) = (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287 : Int) * 3 * 13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH2)) = N3.frac (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287) (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287 : Int) * 13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 = (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287 : Int) * 13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH2)) = q11EdgeS000G010082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 1 4 q11EdgeS000G010082F04LogH2 q11EdgeS000G010082F04LogH1 q11EdgeS000G010082F04LogH2_exact hBridge32
theorem q11EdgeS000G010082F04LogH0_exact : hsum (q11EdgeS000G010082F04LogY ^ 2) 0 6 = q11EdgeS000G010082F04LogH0 := by
  have hBridge1 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt2 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge6 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge8 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F04LogH0 = N3.frac (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348) (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F04LogH1 = N3.frac (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287) (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485) := rfl
  have hInt19 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19613096415814858600609 : Int) * (4445842569853609423201397776139568452638532722811450358172527136489092290324762762644078063472287 : Int) * (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) = (87196738972072947108000385050769489206729756836223644009045250863186568975001323410826750322576520883093087464272822783 : Int) * 920572822704118748704929 * 13166611841339194194427208642313541309525841906675667853291255114359860301255541392175331163847485 := rfl
  have hBridge23 : ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH1) = N3.frac (87196738972072947108000385050769489206729756836223644009045250863186568975001323410826750322576520883093087464272822783) (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 + (87196738972072947108000385050769489206729756836223644009045250863186568975001323410826750322576520883093087464272822783 : Int) * 1) * (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) = (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348 : Int) * 1 * 12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH1)) = N3.frac (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348) (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348 : Int) * 12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 = (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348 : Int) * 12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F04LogY ^ 2) * q11EdgeS000G010082F04LogH1)) = q11EdgeS000G010082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 0 5 q11EdgeS000G010082F04LogH1 q11EdgeS000G010082F04LogH0 q11EdgeS000G010082F04LogH1_exact hBridge32
theorem q11EdgeS000G010082F04LogP0_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F04LogP0 := by
  have hBridge1 : q11EdgeS000G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082F04LogP1_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F04LogP1 := by
  have hBridge1 : q11EdgeS000G010082F04LogP1 = N3.frac (19613096415814858600609) (920572822704118748704929) := rfl
  have hBridge2 : q11EdgeS000G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt4 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge8 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge10 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19613096415814858600609 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 1 * 920572822704118748704929 := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogP0 * (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19613096415814858600609 : Int) * 920572822704118748704929 = (19613096415814858600609 : Int) * 920572822704118748704929 := rfl
  have hBridge19 : (q11EdgeS000G010082F04LogP0 * (q11EdgeS000G010082F04LogY ^ 2)) = q11EdgeS000G010082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 0 q11EdgeS000G010082F04LogP0 q11EdgeS000G010082F04LogP1 q11EdgeS000G010082F04LogP0_exact hBridge19
theorem q11EdgeS000G010082F04LogP2_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F04LogP2 := by
  have hBridge1 : q11EdgeS000G010082F04LogP2 = N3.frac (384673551016049652822336583972456457775170881) (847454321901428851532593881957070954314708895041) := rfl
  have hBridge2 : q11EdgeS000G010082F04LogP1 = N3.frac (19613096415814858600609) (920572822704118748704929) := rfl
  have hBridge3 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt4 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge8 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge10 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge9.trans hBridge8
  have hInt11 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847454321901428851532593881957070954314708895041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19613096415814858600609 : Int) * (19613096415814858600609 : Int) * (847454321901428851532593881957070954314708895041 : Int) = (384673551016049652822336583972456457775170881 : Int) * 920572822704118748704929 * 920572822704118748704929 := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogP1 * (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (384673551016049652822336583972456457775170881) (847454321901428851532593881957070954314708895041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847454321901428851532593881957070954314708895041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847454321901428851532593881957070954314708895041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384673551016049652822336583972456457775170881 : Int) * 847454321901428851532593881957070954314708895041 = (384673551016049652822336583972456457775170881 : Int) * 847454321901428851532593881957070954314708895041 := rfl
  have hBridge19 : (q11EdgeS000G010082F04LogP1 * (q11EdgeS000G010082F04LogY ^ 2)) = q11EdgeS000G010082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 1 q11EdgeS000G010082F04LogP1 q11EdgeS000G010082F04LogP2 q11EdgeS000G010082F04LogP1_exact hBridge19
theorem q11EdgeS000G010082F04LogP3_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F04LogP3 := by
  have hBridge1 : q11EdgeS000G010082F04LogP3 = N3.frac (7544639444691657604703997277231601686847184169536352456637505666529) (780143417225603240409397164929015915505817106329749271616845755340357089) := rfl
  have hBridge2 : q11EdgeS000G010082F04LogP2 = N3.frac (384673551016049652822336583972456457775170881) (847454321901428851532593881957070954314708895041) := rfl
  have hBridge3 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt4 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge8 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge10 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge9.trans hBridge8
  have hInt11 : (847454321901428851532593881957070954314708895041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780143417225603240409397164929015915505817106329749271616845755340357089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384673551016049652822336583972456457775170881 : Int) * (19613096415814858600609 : Int) * (780143417225603240409397164929015915505817106329749271616845755340357089 : Int) = (7544639444691657604703997277231601686847184169536352456637505666529 : Int) * 847454321901428851532593881957070954314708895041 * 920572822704118748704929 := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogP2 * (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (7544639444691657604703997277231601686847184169536352456637505666529) (780143417225603240409397164929015915505817106329749271616845755340357089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780143417225603240409397164929015915505817106329749271616845755340357089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780143417225603240409397164929015915505817106329749271616845755340357089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7544639444691657604703997277231601686847184169536352456637505666529 : Int) * 780143417225603240409397164929015915505817106329749271616845755340357089 = (7544639444691657604703997277231601686847184169536352456637505666529 : Int) * 780143417225603240409397164929015915505817106329749271616845755340357089 := rfl
  have hBridge19 : (q11EdgeS000G010082F04LogP2 * (q11EdgeS000G010082F04LogY ^ 2)) = q11EdgeS000G010082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 2 q11EdgeS000G010082F04LogP2 q11EdgeS000G010082F04LogP3 q11EdgeS000G010082F04LogP2_exact hBridge19
theorem q11EdgeS000G010082F04LogP4_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F04LogP4 := by
  have hBridge1 : q11EdgeS000G010082F04LogP4 = N3.frac (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161) (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681) := rfl
  have hBridge2 : q11EdgeS000G010082F04LogP3 = N3.frac (7544639444691657604703997277231601686847184169536352456637505666529) (780143417225603240409397164929015915505817106329749271616845755340357089) := rfl
  have hBridge3 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt4 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge8 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge10 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge9.trans hBridge8
  have hInt11 : (780143417225603240409397164929015915505817106329749271616845755340357089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7544639444691657604703997277231601686847184169536352456637505666529 : Int) * (19613096415814858600609 : Int) * (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 : Int) = (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161 : Int) * 780143417225603240409397164929015915505817106329749271616845755340357089 * 920572822704118748704929 := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogP3 * (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161) (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161 : Int) * 718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 = (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161 : Int) * 718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 := rfl
  have hBridge19 : (q11EdgeS000G010082F04LogP3 * (q11EdgeS000G010082F04LogY ^ 2)) = q11EdgeS000G010082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 3 q11EdgeS000G010082F04LogP3 q11EdgeS000G010082F04LogP4 q11EdgeS000G010082F04LogP3_exact hBridge19
theorem q11EdgeS000G010082F04LogP5_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F04LogP5 := by
  have hBridge1 : q11EdgeS000G010082F04LogP5 = N3.frac (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049) (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649) := rfl
  have hBridge2 : q11EdgeS000G010082F04LogP4 = N3.frac (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161) (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681) := rfl
  have hBridge3 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt4 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge8 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge10 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge9.trans hBridge8
  have hInt11 : (718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147973740851297354887228363103506560286003949656514166913073995313911952614547128750316161 : Int) * (19613096415814858600609 : Int) * (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 : Int) = (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049 : Int) * 718178827709410592423302289580738616883227740364127337452250278965083289159393166845927154391681 * 920572822704118748704929 := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogP4 * (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049) (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049 : Int) * 661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 = (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049 : Int) * 661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 := rfl
  have hBridge19 : (q11EdgeS000G010082F04LogP4 * (q11EdgeS000G010082F04LogY ^ 2)) = q11EdgeS000G010082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 4 q11EdgeS000G010082F04LogP4 q11EdgeS000G010082F04LogP5 q11EdgeS000G010082F04LogP4_exact hBridge19
theorem q11EdgeS000G010082F04LogP6_exact : (q11EdgeS000G010082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F04LogP6 := by
  have hBridge1 : q11EdgeS000G010082F04LogP6 = N3.frac (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841) (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921) := rfl
  have hBridge2 : q11EdgeS000G010082F04LogP5 = N3.frac (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049) (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649) := rfl
  have hBridge3 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hInt4 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge8 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge10 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge9.trans hBridge8
  have hInt11 : (661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2902223246325296874634648316637252942439542523619522761705277214392784242617987085118297919535424392918777142049 : Int) * (19613096415814858600609 : Int) * (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 : Int) = (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841 : Int) * 661135910630787082536934184271802739060058984942618481810699582303769859036927093590083086747930674054787710353561295649 * 920572822704118748704929 := rfl
  have hBridge15 : (q11EdgeS000G010082F04LogP5 * (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841) (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841 : Int) * 608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 = (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841 : Int) * 608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 := rfl
  have hBridge19 : (q11EdgeS000G010082F04LogP5 * (q11EdgeS000G010082F04LogY ^ 2)) = q11EdgeS000G010082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04LogY ^ 2) 5 q11EdgeS000G010082F04LogP5 q11EdgeS000G010082F04LogP6 q11EdgeS000G010082F04LogP5_exact hBridge19
def q11EdgeS000G010082F04LogPositive : QI := ⟨((2124727137819 : Rat) / 549755813888), ((2124727137851 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082F04LogPositive_exact : logPos q11EdgeS000G010082F04LogArgument q11EdgeS000G010082F04LogK = q11EdgeS000G010082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082F04LogArgument q11EdgeS000G010082F04LogK q11EdgeS000G010082F04LogDown q11EdgeS000G010082F04LogUp q11EdgeS000G010082F04LogY q11EdgeS000G010082F04LogH0 q11EdgeS000G010082F04LogP6 q11EdgeS000G010082F04LogPositive
    q11EdgeS000G010082F04LogDown_exact q11EdgeS000G010082F04LogUp_exact q11EdgeS000G010082F04LogY_exact q11EdgeS000G010082F04LogH0_exact q11EdgeS000G010082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04LogDown = N3.frac (409709048785) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082F04LogUp = N3.frac (819418097571) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F04LogY = N3.frac (-140046765103) (959464862673) := rfl
  have hBridge7 : q11EdgeS000G010082F04LogH0 = N3.frac (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348) (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565) := rfl
  have hBridge8 : q11EdgeS000G010082F04LogP6 = N3.frac (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841) (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409709048785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409709048784 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959464862673 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959464862672 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140046765103 : Int) * 1 < (0 : Int) * 959464862673 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140046765102 rfl
  have hBridge16 : q11EdgeS000G010082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082F04LogY) = N3.frac (140046765103) (959464862673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140046765103) (959464862673))
  have hInt18 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140046765103 : Int) * (12208021767203169460285127096700486371974477814117562477205204259765633984651998039229016674034638878554201110612896576348 : Int) * (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) = (-1709693956803813222681654481916113381281762376744807169472084032896532736480432276599522677370199390310311547191826047190241261583844 : Int) * 959464862673 * 12120825028231096513177126711649716882767748057281338833196159008902447415676996715818189923712062357671108023148623753565 := rfl
  have hBridge22 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0) = N3.frac (-1709693956803813222681654481916113381281762376744807169472084032896532736480432276599522677370199390310311547191826047190241261583844) (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1709693956803813222681654481916113381281762376744807169472084032896532736480432276599522677370199390310311547191826047190241261583844 : Int) * (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) = (-3419387913607626445363308963832226762563524753489614338944168065793065472960864553199045354740398780620623094383652094380482523167688 : Int) * 1 * 11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) = N3.frac (-3419387913607626445363308963832226762563524753489614338944168065793065472960864553199045354740398780620623094383652094380482523167688) (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583953104095329438231806586789551872978973209508883544663355574081693781740172120560948442549376164579430225946354706311111576209219119763758487815732690833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140046765103 : Int) * (56921584350397243628863065846685161376249082289596367948995424467343888196169850555256947671294121838191411355121905765304584550907841 : Int) * (583953104095329438231806586789551872978973209508883544663355574081693781740172120560948442549376164579430225946354706311111576209219119763758487815732690833 : Int) = (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * 959464862673 * 608623751440441654769415988398890331417389641169558866196647081726428347032354211433512672248983450689270123195481767836279914183457338032553921 := rfl
  have hBridge32 : ((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) = N3.frac (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623) (583953104095329438231806586789551872978973209508883544663355574081693781740172120560948442549376164579430225946354706311111576209219119763758487815732690833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959464862673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140046765103 : Int) * (-140046765103 : Int) * (920572822704118748704929 : Int) = (19613096415814858600609 : Int) * 959464862673 * 959464862673 := rfl
  have hBridge37 : (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) = N3.frac (19613096415814858600609) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082F04LogY ^ 2) = (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogY) := pow_two q11EdgeS000G010082F04LogY
  have hBridge39 : (q11EdgeS000G010082F04LogY ^ 2) = N3.frac (19613096415814858600609) (920572822704118748704929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920572822704118748704929 - (19613096415814858600609 : Int) * 1) * (920572822704118748704929 : Int) = (900959726288303890104320 : Int) * 1 * 920572822704118748704929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2)) = N3.frac (900959726288303890104320) (920572822704118748704929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (583953104095329438231806586789551872978973209508883544663355574081693781740172120560948442549376164579430225946354706311111576209219119763758487815732690833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920572822704118748704929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571511797714707319722778610784372802335223087005091203270480472421094637337555259383024320716370264302438991045614517114033799465306036788438263659117936640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900959726288303890104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * 920572822704118748704929 * (571511797714707319722778610784372802335223087005091203270480472421094637337555259383024320716370264302438991045614517114033799465306036788438263659117936640 : Int) = (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * 583953104095329438231806586789551872978973209508883544663355574081693781740172120560948442549376164579430225946354706311111576209219119763758487815732690833 * (900959726288303890104320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))) = N3.frac (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623) (571511797714707319722778610784372802335223087005091203270480472421094637337555259383024320716370264302438991045614517114033799465306036788438263659117936640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571511797714707319722778610784372802335223087005091203270480472421094637337555259383024320716370264302438991045614517114033799465306036788438263659117936640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * (285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 : Int) = (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * 1 * 571511797714707319722778610784372802335223087005091203270480472421094637337555259383024320716370264302438991045614517114033799465306036788438263659117936640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2)))) = N3.frac (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623) (285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G010082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G010082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819418097571 : Int) * 549755813888 - (409709048785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G010082F04LogUp - q11EdgeS000G010082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819418097570 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409709048785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819418097570 : Int) = (1 : Int) * 1099511627776 * (409709048785 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082F04LogUp - q11EdgeS000G010082F04LogDown) / q11EdgeS000G010082F04LogDown) = N3.frac (1) (819418097570) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3419387913607626445363308963832226762563524753489614338944168065793065472960864553199045354740398780620623094383652094380482523167688 : Int) * 285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 - (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * 11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245) * (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 : Int) = (-924219239702927010579013719711617228717644822755317917659069393788070807619034750472697823352476501625586002030836801652836786852153939756005777550158562501 : Int) * 11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 * 285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) = N3.frac (-924219239702927010579013719711617228717644822755317917659069393788070807619034750472697823352476501625586002030836801652836786852153939756005777550158562501) (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-924219239702927010579013719711617228717644822755317917659069393788070807619034750472697823352476501625586002030836801652836786852153939756005777550158562501 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520) * (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 : Int) = (1158567416315652248206708803422579380371134984412786014629207167103983532964728394710459415369991526686059061690274296187516893603384004940300598427944912692353814114658379 : Int) * 3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogK : Rat) * L2.lo)) = N3.frac (1158567416315652248206708803422579380371134984412786014629207167103983532964728394710459415369991526686059061690274296187516893603384004940300598427944912692353814114658379) (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (628662977486178051695056471862810082568745395705600323597528519663204101071310785321326752788007290732682890150175968825437179411836640467282090025029730304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3419387913607626445363308963832226762563524753489614338944168065793065472960864553199045354740398780620623094383652094380482523167688 : Int) * 285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 + (7971683752810683623230049093583138606455203430630419962834920095199888404531693445002683872330490737097855160402804452643312599849993153927872623 : Int) * 11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245) * (628662977486178051695056471862810082568745395705600323597528519663204101071310785321326752788007290732682890150175968825437179411836640467282090025029730304 : Int) = (-184843847905509993603435736000111229731763154682660688437040030921140513104927441114600113512483491286863041162936797624795017778800212511861185632749072959 : Int) * 11629505721195210364123701015317715678204087029932902301318134757147658494136133401267571601989826256396522267530042794783188519179245 * 285755898857353659861389305392186401167611543502545601635240236210547318668777629691512160358185132151219495522807258557016899732653018394219131829558968320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) = N3.frac (-184843847905509993603435736000111229731763154682660688437040030921140513104927441114600113512483491286863041162936797624795017778800212511861185632749072959) (628662977486178051695056471862810082568745395705600323597528519663204101071310785321326752788007290732682890150175968825437179411836640467282090025029730304) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (628662977486178051695056471862810082568745395705600323597528519663204101071310785321326752788007290732682890150175968825437179411836640467282090025029730304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819418097570 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-184843847905509993603435736000111229731763154682660688437040030921140513104927441114600113512483491286863041162936797624795017778800212511861185632749072959 : Int) * 819418097570 + (1 : Int) * 628662977486178051695056471862810082568745395705600323597528519663204101071310785321326752788007290732682890150175968825437179411836640467282090025029730304) * (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 : Int) = (-924219239523713934987456184829042429806263715770757802724814906212087881891459342240498195666327539124167266054355398764831872522718561380389254164105952059 : Int) * 628662977486178051695056471862810082568745395705600323597528519663204101071310785321326752788007290732682890150175968825437179411836640467282090025029730304 * 819418097570 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogUp - q11EdgeS000G010082F04LogDown) / q11EdgeS000G010082F04LogDown)) = N3.frac (-924219239523713934987456184829042429806263715770757802724814906212087881891459342240498195666327539124167266054355398764831872522718561380389254164105952059) (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-924219239523713934987456184829042429806263715770757802724814906212087881891459342240498195666327539124167266054355398764831872522718561380389254164105952059 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520) * (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 : Int) = (1158567416332743338944091446569777117155329244165101957146613330266896944623540084451793925288041175548998756911233160553093199091392566784208873914739166008853377589385141 : Int) * 3143314887430890258475282359314050412843726978528001617987642598316020505356553926606633763940036453663414450750879844127185897059183202336410450125148651520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogUp - q11EdgeS000G010082F04LogDown) / q11EdgeS000G010082F04LogDown)) + ((q11EdgeS000G010082F04LogK : Rat) * L2.hi)) = N3.frac (1158567416332743338944091446569777117155329244165101957146613330266896944623540084451793925288041175548998756911233160553093199091392566784208873914739166008853377589385141) (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249454275638 : Int) * 299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 ≤ (1158567416315652248206708803422579380371134984412786014629207167103983532964728394710459415369991526686059061690274296187516893603384004940300598427944912692353814114658379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125440993587003680422261314184478369796831406250840427118719417036407283899788875362329383084018444158452373053873822635997149850174964404157751280368866130158596447535104 rfl
  have hInt115 : (1158567416315652248206708803422579380371134984412786014629207167103983532964728394710459415369991526686059061690274296187516893603384004940300598427944912692353814114658379 : Int) * 1099511627776 < ((4249454275638 : Int)+1) * 299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174328874065020613331866413258649301716127785884779844372106483834490057385588047875150185773178025497863854930638491600375406555768257864558150106383133869841403552464895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogK : Rat) * L2.lo))) = N3.frac (4249454275638) 1099511627776 := root129_rdn_cert (4249454275638 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249454275702 : Int)-1) * 299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 < (1158567416332743338944091446569777117155329244165101957146613330266896944623540084451793925288041175548998756911233160553093199091392566784208873914739166008853377589385141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31792328636379274456929629800057233344666844855660995786261589691492104272830101919102329556692668732338960160803213201061977896103971597244219941914420620415319897276415 rfl
  have hInt119 : (1158567416332743338944091446569777117155329244165101957146613330266896944623540084451793925288041175548998756911233160553093199091392566784208873914739166008853377589385141 : Int) * 1099511627776 ≤ (4249454275702 : Int) * 299769867652024293754127727443127671512959192135620271490825900870897341285376923237479568857196469656316227984512314236372556405943222268715901386752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267977539015645019297198097643070438168292347279959275704564311179405237012546821318377239300503800923977267823709101035310578509839250671471681444837579379584680102723584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogUp - q11EdgeS000G010082F04LogDown) / q11EdgeS000G010082F04LogDown)) + ((q11EdgeS000G010082F04LogK : Rat) * L2.hi))) = N3.frac (4249454275702) 1099511627776 := root129_rup_cert (4249454275702 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082F04LogPositive.lo = N3.frac (2124727137819) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G010082F04LogPositive.hi = N3.frac (2124727137851) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249454275638 : Int) * 549755813888 = (2124727137819 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogK : Rat) * L2.lo))) = q11EdgeS000G010082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249454275702 : Int) * 549755813888 = (2124727137851 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082F04LogY * q11EdgeS000G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F04LogY) * q11EdgeS000G010082F04LogP6) / ((1 : Rat) - (q11EdgeS000G010082F04LogY ^ 2))))) + ((q11EdgeS000G010082F04LogUp - q11EdgeS000G010082F04LogDown) / q11EdgeS000G010082F04LogDown)) + ((q11EdgeS000G010082F04LogK : Rat) * L2.hi))) = q11EdgeS000G010082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082F04LogValue : QI := ⟨((2124727137819 : Rat) / 549755813888), ((2124727137851 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082F04LogValue_exact : logI q11EdgeS000G010082F04LogArgument = q11EdgeS000G010082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082F04LogArgument q11EdgeS000G010082F04LogK q11EdgeS000G010082F04LogPositive q11EdgeS000G010082F04LogValue q11EdgeS000G010082F04LogK_exact q11EdgeS000G010082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04LogArgument = N3.frac (1192564953810855893792291324973102234585115241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (1192564953810855893792291324973102234585115241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192564953810855893792291324973102234585115240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F04LogPositive.lo = N3.frac (2124727137819) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G010082F04LogPositive.hi = N3.frac (2124727137851) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G010082F04LogValue.lo = N3.frac (2124727137819) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G010082F04LogValue.hi = N3.frac (2124727137851) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124727137819 : Int) * 549755813888 = (2124727137819 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G010082F04LogPositive.lo = q11EdgeS000G010082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124727137851 : Int) * 549755813888 = (2124727137851 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G010082F04LogPositive.hi = q11EdgeS000G010082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082F04AtanMagnitude : Rat := ((34533410640967904589421 : Rat) / 92213410850000000000)
def q11EdgeS000G010082F04AtanReduced : Rat := ((92213410850000000000 : Rat) / 34533410640967904589421)
def q11EdgeS000G010082F04AtanRatio : Rat := ((92213410850000000000 : Rat) / 34533410640967904589421)
def q11EdgeS000G010082F04AtanDown : Rat := ((1467994553 : Rat) / 549755813888)
def q11EdgeS000G010082F04AtanUp : Rat := ((2935989107 : Rat) / 1099511627776)
def q11EdgeS000G010082F04AtanIndex : Nat := 0
theorem q11EdgeS000G010082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082F04AtanArgument = q11EdgeS000G010082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082F04AtanArgument = N3.frac (34533410640967904589421) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (34533410640967904589421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34533410640967904589421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082F04AtanMagnitude = N3.frac (34533410640967904589421) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34533410640967904589421 : Int) * 92213410850000000000 = (34533410640967904589421 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082F04AtanArgument = q11EdgeS000G010082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082F04AtanMagnitude = q11EdgeS000G010082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G010082F04AtanMagnitude = N3.frac (34533410640967904589421) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (34533410640967904589421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34441197230117904589420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (34533410640967904589421 : Int) = (92213410850000000000 : Int) * 1 * (34533410640967904589421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082F04AtanMagnitude) = N3.frac (92213410850000000000) (34533410640967904589421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082F04AtanReduced = N3.frac (92213410850000000000) (34533410640967904589421) := rfl
  have hInt14 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 34533410640967904589421 = (92213410850000000000 : Int) * 34533410640967904589421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082F04AtanMagnitude) = q11EdgeS000G010082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082F04AtanIndex_exact : atIdx q11EdgeS000G010082F04AtanReduced = q11EdgeS000G010082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G010082F04AtanReduced = N3.frac (92213410850000000000) (34533410640967904589421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34533410640967904589421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34533410640967904589420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 34533410640967904589421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33795703354167904589420 rfl
  have hBridge13 : q11EdgeS000G010082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082F04AtanIndex]
theorem q11EdgeS000G010082F04AtanRatio_exact : (q11EdgeS000G010082F04AtanReduced - (q11EdgeS000G010082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082F04AtanReduced * ((q11EdgeS000G010082F04AtanIndex : Rat) / 4)) = q11EdgeS000G010082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G010082F04AtanReduced = N3.frac (92213410850000000000) (34533410640967904589421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 34533410640967904589421) * (34533410640967904589421 : Int) = (92213410850000000000 : Int) * 34533410640967904589421 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082F04AtanReduced - ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (34533410640967904589421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34533410640967904589421 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082F04AtanReduced * ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082F04AtanReduced * ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (34533410640967904589421 : Int) = (92213410850000000000 : Int) * 34533410640967904589421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F04AtanReduced - ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F04AtanReduced * ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (34533410640967904589421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082F04AtanRatio = N3.frac (92213410850000000000) (34533410640967904589421) := rfl
  have hInt35 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34533410640967904589421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 34533410640967904589421 = (92213410850000000000 : Int) * 34533410640967904589421 := rfl
  have hBridge38 : ((q11EdgeS000G010082F04AtanReduced - ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F04AtanReduced * ((q11EdgeS000G010082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082F04AtanDown_exact : rdn q11EdgeS000G010082F04AtanRatio = q11EdgeS000G010082F04AtanDown := by
  have hBridge1 : q11EdgeS000G010082F04AtanRatio = N3.frac (92213410850000000000) (34533410640967904589421) := rfl
  have hInt2 : 0 < (34533410640967904589421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2935989106 : Int) * 34533410640967904589421 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31554314599412541152374 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((2935989106 : Int)+1) * 34533410640967904589421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2979096041555363437046 rfl
  have hBridge5 : (rdn q11EdgeS000G010082F04AtanRatio) = N3.frac (2935989106) 1099511627776 := root129_rdn_cert (2935989106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2935989106 : Int) * 549755813888 = (1467994553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082F04AtanRatio) = q11EdgeS000G010082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082F04AtanUp_exact : rup q11EdgeS000G010082F04AtanRatio = q11EdgeS000G010082F04AtanUp := by
  have hBridge1 : q11EdgeS000G010082F04AtanRatio = N3.frac (92213410850000000000) (34533410640967904589421) := rfl
  have hInt2 : 0 < (34533410640967904589421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2935989107 : Int)-1) * 34533410640967904589421 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31554314599412541152373 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (2935989107 : Int) * 34533410640967904589421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2979096041555363437047 rfl
  have hBridge5 : (rup q11EdgeS000G010082F04AtanRatio) = N3.frac (2935989107) 1099511627776 := root129_rup_cert (2935989107 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F04AtanUp = N3.frac (2935989107) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2935989107 : Int) * 1099511627776 = (2935989107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082F04AtanRatio) = q11EdgeS000G010082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082F04AtanH0 : Rat := ((8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G010082F04AtanH1 : Rat := ((9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G010082F04AtanH2 : Rat := ((19131543434710871191588310387582365011114132842730330293299020710591247637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G010082F04AtanH3 : Rat := ((9042991230314715798617016496642288668156158660575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G010082F04AtanH4 : Rat := ((3324526608868161491413703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G010082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F04AtanP1 : Rat := ((2155008007637669809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G010082F04AtanP2 : Rat := ((4644059512982479137840944111310096481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G010082F04AtanP3 : Rat := ((10007985438423139535385861744486276680336307329810842129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G010082F04AtanP4 : Rat := ((21567288760123061315828856542672765547649092602426361734173706609528583361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G010082F04AtanP5 : Rat := ((46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G010082F04AtanP6 : Rat := ((100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G010082F04AtanH6_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 6 0 = q11EdgeS000G010082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082F04AtanH5_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 5 1 = q11EdgeS000G010082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2155008007637669809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH6)) = q11EdgeS000G010082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F04AtanDown ^ 2) 5 0 q11EdgeS000G010082F04AtanH6 q11EdgeS000G010082F04AtanH5 q11EdgeS000G010082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5c7bca76e05bfb0 : q11EdgeS000G010082F04AtanH4 = N3.frac (3324526608868161491413703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanH4_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 4 2 = q11EdgeS000G010082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH4 = N3.frac (3324526608868161491413703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5c7bca76e05bfb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2155008007637669809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2155008007637669809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH5) = N3.frac (-2155008007637669809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2155008007637669809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324526608868161491413703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH5)) = N3.frac (3324526608868161491413703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324526608868161491413703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324526608868161491413703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH5)) = q11EdgeS000G010082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F04AtanDown ^ 2) 4 1 q11EdgeS000G010082F04AtanH5 q11EdgeS000G010082F04AtanH4 q11EdgeS000G010082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dbf91a482dd41bf1 : q11EdgeS000G010082F04AtanH3 = N3.frac (9042991230314715798617016496642288668156158660575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanH3_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 3 3 = q11EdgeS000G010082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH3 = N3.frac (9042991230314715798617016496642288668156158660575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dbf91a482dd41bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F04AtanH4 = N3.frac (3324526608868161491413703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5c7bca76e05bfb0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2155008007637669809 : Int) * (3324526608868161491413703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7164381463715395469057969958930852131992727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH4) = N3.frac (-7164381463715395469057969958930852131992727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7164381463715395469057969958930852131992727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042991230314715798617016496642288668156158660575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH4)) = N3.frac (9042991230314715798617016496642288668156158660575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042991230314715798617016496642288668156158660575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042991230314715798617016496642288668156158660575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH4)) = q11EdgeS000G010082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F04AtanDown ^ 2) 3 2 q11EdgeS000G010082F04AtanH4 q11EdgeS000G010082F04AtanH3 q11EdgeS000G010082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_370138a36faf60c0 : q11EdgeS000G010082F04AtanH2 = N3.frac (19131543434710871191588310387582365011114132842730330293299020710591247637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanH2_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 2 4 = q11EdgeS000G010082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH2 = N3.frac (19131543434710871191588310387582365011114132842730330293299020710591247637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_370138a36faf60c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F04AtanH3 = N3.frac (9042991230314715798617016496642288668156158660575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dbf91a482dd41bf1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2155008007637669809 : Int) * (9042991230314715798617016496642288668156158660575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19487718514325436166572529909908616068245625196247522299287556080175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH3) = N3.frac (-19487718514325436166572529909908616068245625196247522299287556080175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19487718514325436166572529909908616068245625196247522299287556080175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131543434710871191588310387582365011114132842730330293299020710591247637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH3)) = N3.frac (19131543434710871191588310387582365011114132842730330293299020710591247637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131543434710871191588310387582365011114132842730330293299020710591247637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131543434710871191588310387582365011114132842730330293299020710591247637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH3)) = q11EdgeS000G010082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F04AtanDown ^ 2) 2 3 q11EdgeS000G010082F04AtanH3 q11EdgeS000G010082F04AtanH2 q11EdgeS000G010082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_60b74a6e796b467f : q11EdgeS000G010082F04AtanH1 = N3.frac (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanH1_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 1 5 = q11EdgeS000G010082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH1 = N3.frac (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60b74a6e796b467f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F04AtanH2 = N3.frac (19131543434710871191588310387582365011114132842730330293299020710591247637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_370138a36faf60c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2155008007637669809 : Int) * (19131543434710871191588310387582365011114132842730330293299020710591247637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-41228629300269816795705725135804990262429962935350965490838524833217868878264594616757491333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH2) = N3.frac (-41228629300269816795705725135804990262429962935350965490838524833217868878264594616757491333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-41228629300269816795705725135804990262429962935350965490838524833217868878264594616757491333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH2)) = N3.frac (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH2)) = q11EdgeS000G010082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F04AtanDown ^ 2) 1 4 q11EdgeS000G010082F04AtanH2 q11EdgeS000G010082F04AtanH1 q11EdgeS000G010082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a8bf4b5a0b3cc1d : q11EdgeS000G010082F04AtanH0 = N3.frac (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanH0_exact : hsum (-q11EdgeS000G010082F04AtanDown ^ 2) 0 6 = q11EdgeS000G010082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge8 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (-2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F04AtanH0 = N3.frac (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4a8bf4b5a0b3cc1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F04AtanH1 = N3.frac (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60b74a6e796b467f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2155008007637669809 : Int) * (9636931531091993265988868632657023149564908364263369138444013290516822185555496091954294220679547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20767664618559195230573601583599434629209231205500466699885865186486257490224657335368848075454989998563359585696523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH1) = N3.frac (-20767664618559195230573601583599434629209231205500466699885865186486257490224657335368848075454989998563359585696523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20767664618559195230573601583599434629209231205500466699885865186486257490224657335368848075454989998563359585696523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH1)) = N3.frac (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F04AtanDown ^ 2)) * q11EdgeS000G010082F04AtanH1)) = q11EdgeS000G010082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F04AtanDown ^ 2) 0 5 q11EdgeS000G010082F04AtanH1 q11EdgeS000G010082F04AtanH0 q11EdgeS000G010082F04AtanH1_exact hBridge33
theorem q11EdgeS000G010082F04AtanP0_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29e3c9de19f12083 : q11EdgeS000G010082F04AtanP1 = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanP1_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP1 = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29e3c9de19f12083
  have hBridge2 : q11EdgeS000G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge10 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2155008007637669809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04AtanP0 * (q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2155008007637669809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2155008007637669809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F04AtanP0 * (q11EdgeS000G010082F04AtanDown ^ 2)) = q11EdgeS000G010082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04AtanDown ^ 2) 0 q11EdgeS000G010082F04AtanP0 q11EdgeS000G010082F04AtanP1 q11EdgeS000G010082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_077dc60462db2a2a : q11EdgeS000G010082F04AtanP2 = N3.frac (4644059512982479137840944111310096481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanP2_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP2 = N3.frac (4644059512982479137840944111310096481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_077dc60462db2a2a
  have hBridge2 : q11EdgeS000G010082F04AtanP1 = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29e3c9de19f12083
  have hBridge3 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge10 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2155008007637669809 : Int) * (2155008007637669809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4644059512982479137840944111310096481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04AtanP1 * (q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (4644059512982479137840944111310096481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4644059512982479137840944111310096481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4644059512982479137840944111310096481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F04AtanP1 * (q11EdgeS000G010082F04AtanDown ^ 2)) = q11EdgeS000G010082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04AtanDown ^ 2) 1 q11EdgeS000G010082F04AtanP1 q11EdgeS000G010082F04AtanP2 q11EdgeS000G010082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35019fb59e12ca55 : q11EdgeS000G010082F04AtanP3 = N3.frac (10007985438423139535385861744486276680336307329810842129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanP3_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP3 = N3.frac (10007985438423139535385861744486276680336307329810842129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35019fb59e12ca55
  have hBridge2 : q11EdgeS000G010082F04AtanP2 = N3.frac (4644059512982479137840944111310096481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_077dc60462db2a2a
  have hBridge3 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge10 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4644059512982479137840944111310096481 : Int) * (2155008007637669809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10007985438423139535385861744486276680336307329810842129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04AtanP2 * (q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (10007985438423139535385861744486276680336307329810842129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10007985438423139535385861744486276680336307329810842129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10007985438423139535385861744486276680336307329810842129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F04AtanP2 * (q11EdgeS000G010082F04AtanDown ^ 2)) = q11EdgeS000G010082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04AtanDown ^ 2) 2 q11EdgeS000G010082F04AtanP2 q11EdgeS000G010082F04AtanP3 q11EdgeS000G010082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a07e9f2bce4142f : q11EdgeS000G010082F04AtanP4 = N3.frac (21567288760123061315828856542672765547649092602426361734173706609528583361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanP4_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP4 = N3.frac (21567288760123061315828856542672765547649092602426361734173706609528583361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a07e9f2bce4142f
  have hBridge2 : q11EdgeS000G010082F04AtanP3 = N3.frac (10007985438423139535385861744486276680336307329810842129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35019fb59e12ca55
  have hBridge3 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge10 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10007985438423139535385861744486276680336307329810842129 : Int) * (2155008007637669809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (21567288760123061315828856542672765547649092602426361734173706609528583361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04AtanP3 * (q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (21567288760123061315828856542672765547649092602426361734173706609528583361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21567288760123061315828856542672765547649092602426361734173706609528583361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (21567288760123061315828856542672765547649092602426361734173706609528583361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F04AtanP3 * (q11EdgeS000G010082F04AtanDown ^ 2)) = q11EdgeS000G010082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04AtanDown ^ 2) 3 q11EdgeS000G010082F04AtanP3 q11EdgeS000G010082F04AtanP4 q11EdgeS000G010082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4c2d5864576badb : q11EdgeS000G010082F04AtanP5 = N3.frac (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanP5_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP5 = N3.frac (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c4c2d5864576badb
  have hBridge2 : q11EdgeS000G010082F04AtanP4 = N3.frac (21567288760123061315828856542672765547649092602426361734173706609528583361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a07e9f2bce4142f
  have hBridge3 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge10 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21567288760123061315828856542672765547649092602426361734173706609528583361 : Int) * (2155008007637669809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04AtanP4 * (q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F04AtanP4 * (q11EdgeS000G010082F04AtanDown ^ 2)) = q11EdgeS000G010082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04AtanDown ^ 2) 4 q11EdgeS000G010082F04AtanP4 q11EdgeS000G010082F04AtanP5 q11EdgeS000G010082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8fe8eb30f2ce3c10 : q11EdgeS000G010082F04AtanP6 = N3.frac (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanP6_exact : (q11EdgeS000G010082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G010082F04AtanP6 = N3.frac (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fe8eb30f2ce3c10
  have hBridge2 : q11EdgeS000G010082F04AtanP5 = N3.frac (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c4c2d5864576badb
  have hBridge3 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1467994553 : Int) * (1467994553 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2155008007637669809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F04AtanDown ^ 2) = (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanDown) := pow_two q11EdgeS000G010082F04AtanDown
  have hBridge10 : (q11EdgeS000G010082F04AtanDown ^ 2) = N3.frac (2155008007637669809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46477679981099108345278661016874022564272077340784454443835274295998375904842100858849448049 : Int) * (2155008007637669809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F04AtanP5 * (q11EdgeS000G010082F04AtanDown ^ 2)) = N3.frac (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F04AtanP5 * (q11EdgeS000G010082F04AtanDown ^ 2)) = q11EdgeS000G010082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F04AtanDown ^ 2) 5 q11EdgeS000G010082F04AtanP5 q11EdgeS000G010082F04AtanP6 q11EdgeS000G010082F04AtanP5_exact hBridge19
def q11EdgeS000G010082F04AtanSeries : QI := ⟨((50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Rat) / (45045 * 2 ^ 507)), ((50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G010082F04AtanShifted : QI := ⟨((50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Rat) / (45045 * 2 ^ 507)), ((50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G010082F04AtanPositive : QI := ⟨((564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G010082F04AtanValue : QI := ⟨((1724172844049 : Rat) / 1099511627776), ((1724172844051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c199265798a994d1 : q11EdgeS000G010082F04AtanSeries.lo = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd001e41900dc2cf : q11EdgeS000G010082F04AtanSeries.hi = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanSeries_exact : atser q11EdgeS000G010082F04AtanRatio = q11EdgeS000G010082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082F04AtanRatio q11EdgeS000G010082F04AtanDown q11EdgeS000G010082F04AtanUp q11EdgeS000G010082F04AtanH0 q11EdgeS000G010082F04AtanP6 q11EdgeS000G010082F04AtanSeries
    q11EdgeS000G010082F04AtanDown_exact q11EdgeS000G010082F04AtanUp_exact q11EdgeS000G010082F04AtanH0_exact q11EdgeS000G010082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04AtanDown = N3.frac (1467994553) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082F04AtanUp = N3.frac (2935989107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F04AtanH0 = N3.frac (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4a8bf4b5a0b3cc1d
  have hBridge7 : q11EdgeS000G010082F04AtanP6 = N3.frac (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fe8eb30f2ce3c10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1467994553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1467994553 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1467994553 : Int) * (8737768126447821150919769359006264197979853771387211952617513659460344773789731200529892315835203437515279259770853819637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (12826996015002416688268412359037497335513338940132934400299004144490883047425342569712032633322634291919305807617485435386360437261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanH0) = N3.frac (12826996015002416688268412359037497335513338940132934400299004144490883047425342569712032633322634291919305807617485435386360437261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1467994553 : Int) * (100159772535689600460946627166206430558710802541534832769522998872287428721722491249073001982946791840161252641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) = N3.frac (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) / (13 : Rat)) = N3.frac (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12826996015002416688268412359037497335513338940132934400299004144490883047425342569712032633322634291919305807617485435386360437261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanH0) - ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) / (13 : Rat))) = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12826996015002416688268412359037497335513338940132934400299004144490883047425342569712032633322634291919305807617485435386360437261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (147034000512111331575415937903712865733760204833231690765425666752743088013864369931229333210324089310181565518644864473 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50397381679548731283639630908447550410249601984875149120445843333562283037674728355310037658327042337551646398495410810387586192468617603869340696266376737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanH0) + ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) / (13 : Rat))) = N3.frac (50397381679548731283639630908447550410249601984875149120445843333562283037674728355310037658327042337551646398495410810387586192468617603869340696266376737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2935989107 : Int) * 549755813888 - (1467994553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G010082F04AtanUp - q11EdgeS000G010082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((50397381679548731283639630908447550410249601984875149120445843333562283037674728355310037658327042337551646398495410810387586192468617603869340696266376737 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanH0) + ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F04AtanUp - q11EdgeS000G010082F04AtanDown)) = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082F04AtanSeries.lo = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c199265798a994d1
  have hBridge52 : q11EdgeS000G010082F04AtanSeries.hi = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd001e41900dc2cf
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanH0) - ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) / (13 : Rat))) = q11EdgeS000G010082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanH0) + ((q11EdgeS000G010082F04AtanDown * q11EdgeS000G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F04AtanUp - q11EdgeS000G010082F04AtanDown)) = q11EdgeS000G010082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e809d26c73c969fb : q11EdgeS000G010082F04AtanShifted.lo = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_030b806b62721a75 : q11EdgeS000G010082F04AtanShifted.hi = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanShifted_exact : atanS q11EdgeS000G010082F04AtanReduced = q11EdgeS000G010082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082F04AtanReduced q11EdgeS000G010082F04AtanRatio q11EdgeS000G010082F04AtanIndex q11EdgeS000G010082F04AtanSeries q11EdgeS000G010082F04AtanShifted
    q11EdgeS000G010082F04AtanIndex_exact q11EdgeS000G010082F04AtanRatio_exact q11EdgeS000G010082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04AtanSeries.lo = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c199265798a994d1
  have hBridge5 : q11EdgeS000G010082F04AtanSeries.hi = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd001e41900dc2cf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082F04AtanSeries.lo) = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082F04AtanSeries.hi) = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082F04AtanShifted.lo = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e809d26c73c969fb
  have hBridge17 : q11EdgeS000G010082F04AtanShifted.hi = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_030b806b62721a75
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082F04AtanSeries.lo) = q11EdgeS000G010082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082F04AtanSeries.hi) = q11EdgeS000G010082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_250ca03f74d66b8e : q11EdgeS000G010082F04AtanPositive.lo = N3.frac (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_127df81775aec3d2 : q11EdgeS000G010082F04AtanPositive.hi = N3.frac (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F04AtanPositive_exact : atanP q11EdgeS000G010082F04AtanMagnitude = q11EdgeS000G010082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082F04AtanMagnitude q11EdgeS000G010082F04AtanReduced q11EdgeS000G010082F04AtanShifted q11EdgeS000G010082F04AtanPositive
    q11EdgeS000G010082F04AtanReduced_exact q11EdgeS000G010082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04AtanMagnitude = N3.frac (34533410640967904589421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (34533410640967904589421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34441197230117904589420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082F04AtanShifted.lo = N3.frac (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e809d26c73c969fb
  have hBridge24 : q11EdgeS000G010082F04AtanShifted.hi = N3.frac (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_030b806b62721a75
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (50397381696714156509345669734446579611425526819158059683964352304564568834345244709696798200114052641811289445479590999885115651492720883224020971122558497 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F04AtanShifted.hi) = N3.frac (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (50397381679548731283639630908446531464626053053347331487996170603402748079455234059693033258456445827951710318411787391108438646529698045620296487355578847 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F04AtanShifted.lo) = N3.frac (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082F04AtanPositive.lo = N3.frac (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_250ca03f74d66b8e
  have hBridge46 : q11EdgeS000G010082F04AtanPositive.hi = N3.frac (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_127df81775aec3d2
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F04AtanShifted.hi) = q11EdgeS000G010082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F04AtanShifted.lo) = q11EdgeS000G010082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082F04AtanValue_exact : atanI q11EdgeS000G010082F04AtanArgument = q11EdgeS000G010082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082F04AtanArgument q11EdgeS000G010082F04AtanMagnitude q11EdgeS000G010082F04AtanPositive q11EdgeS000G010082F04AtanValue
    q11EdgeS000G010082F04AtanMagnitude_exact q11EdgeS000G010082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04AtanArgument = N3.frac (34533410640967904589421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (34533410640967904589421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34533410640967904589421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F04AtanPositive.lo = N3.frac (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_250ca03f74d66b8e
  have hBridge10 : q11EdgeS000G010082F04AtanPositive.hi = N3.frac (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_127df81775aec3d2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724172844049 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 350081928644074194678968191178947716385237790935544311810641799019176027424862235640970568980191420248400691891215446679963069893939090128659520247000145742201263275114496 rfl
  have hInt13 : (564501953711180151250001033285775441079297036648058088958976688877799709101144273197733284279932818551275921780238578221229711153735434746510864394407359504826749749319971 : Int) * 1099511627776 < ((1724172844049 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9903129785324512681246969694097214795422953605495369444912057611415639711486800796326553355795769104288982636435782320550092511113174349092392656475054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G010082F04AtanPositive.lo) = N3.frac (1724172844049) 1099511627776 := root129_rdn_cert (1724172844049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724172844051 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 350081930623112982522722773530173102839328736790986236272350319449686398156962029008288249047505145437605412846391274040999273789955909413178808224532287210190240871350271 rfl
  have hInt17 : (564501953711507555755159914701770396960206683958271449147182242159929533300018668965757225070709046285301464916162208542245034011484222180377636987510329637068109411493597 : Int) * 1099511627776 ≤ (1724172844051 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9903127806285724837492387342871828341332007750053444983203537180905268979387007429008873288482043915084261681259954959513888615096355064573104678942912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G010082F04AtanPositive.hi) = N3.frac (1724172844051) 1099511627776 := root129_rup_cert (1724172844051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082F04AtanValue.lo = N3.frac (1724172844049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082F04AtanValue.hi = N3.frac (1724172844051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724172844049 : Int) * 1099511627776 = (1724172844049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082F04AtanPositive.lo) = q11EdgeS000G010082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724172844051 : Int) * 1099511627776 = (1724172844051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082F04AtanPositive.hi) = q11EdgeS000G010082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082F04 : EV := ⟨⟨((3556087358303 : Rat) / 549755813888), ((1778043679207 : Rat) / 274877906944)⟩, ⟨((2124727137819 : Rat) / 1099511627776), ((2124727137851 : Rat) / 1099511627776)⟩, ⟨((1724172844049 : Rat) / 1099511627776), ((1724172844051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082F04AtU_exact : edge q11EdgeS000G010082F04U q11EdgeS000G010082Y = q11EdgeS000G010082F04 := by
  refine q11Edge082_exact q11EdgeS000G010082F04U q11EdgeS000G010082Y q11EdgeS000G010082F04LogArgument q11EdgeS000G010082F04AtanArgument q11EdgeS000G010082F04LogValue q11EdgeS000G010082F04AtanValue q11EdgeS000G010082F04
    q11EdgeS000G010082F04LogArgument_exact q11EdgeS000G010082F04AtanArgument_exact q11EdgeS000G010082F04LogValue_exact q11EdgeS000G010082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F04U = N3.frac (34533410640967904589421) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (34533410640967904589421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34533410640967904589421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082F04LogValue.lo = N3.frac (2124727137819) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G010082F04LogValue.hi = N3.frac (2124727137851) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124727137819 : Int) * (1099511627776 : Int) = (2124727137819 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) = N3.frac (2124727137819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124727137851 : Int) * (1099511627776 : Int) = (2124727137851 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) = N3.frac (2124727137851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082F04AtanValue.lo = N3.frac (1724172844049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082F04AtanValue.hi = N3.frac (1724172844051) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124727137819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025215510043 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) - (1 : Rat)) = N3.frac (1025215510043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34533410640967904589421 : Int) * (1025215510043 : Int) * (5497914710710159613611233771520000 : Int) = (35404188203804273854836211017055103 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) - (1 : Rat))) = N3.frac (35404188203804273854836211017055103) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1724172844049 : Int) * (8590491735484624396267552768 : Int) = (248424779444849085205703125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.lo) = N3.frac (248424779444849085205703125) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35404188203804273854836211017055103 : Int) * 8590491735484624396267552768 + (248424779444849085205703125 : Int) * 5497914710710159613611233771520000) * (5497914710710159613611233771520000 : Int) = (35563180062648977269367861017055103 : Int) * 5497914710710159613611233771520000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.lo)) = N3.frac (35563180062648977269367861017055103) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124727137851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025215510075 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025215510075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219916588428406384544449350860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34533410640967904589421 : Int) * (1025215510075 : Int) * (219916588428406384544449350860800 : Int) = (1416167528196373719813887358556663 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) - (1 : Rat))) = N3.frac (1416167528196373719813887358556663) (219916588428406384544449350860800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1724172844051 : Int) * (8590491735484624396267552768 : Int) = (248424779445137252114609375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.hi) = N3.frac (248424779445137252114609375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219916588428406384544449350860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219916588428406384544449350860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1416167528196373719813887358556663 : Int) * 8590491735484624396267552768 + (248424779445137252114609375 : Int) * 219916588428406384544449350860800) * (219916588428406384544449350860800 : Int) = (1422527202550169233468021358556663 : Int) * 219916588428406384544449350860800 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.hi)) = N3.frac (1422527202550169233468021358556663) (219916588428406384544449350860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497914710710159613611233771520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7112174716606 : Int) * 5497914710710159613611233771520000 ≤ (35563180062648977269367861017055103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5178733003777480183318643556220928 rfl
  have hInt80 : (35563180062648977269367861017055103 : Int) * 1099511627776 < ((7112174716606 : Int)+1) * 5497914710710159613611233771520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319181706932679430292590215299071 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.lo))) = N3.frac (7112174716606) 1099511627776 := root129_rdn_cert (7112174716606 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219916588428406384544449350860800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7112174716828 : Int)-1) * 219916588428406384544449350860800 < (1422527202550169233468021358556663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215149234400410235517272365989887 rfl
  have hInt84 : (1422527202550169233468021358556663 : Int) * 1099511627776 ≤ (7112174716828 : Int) * 219916588428406384544449350860800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4767354027996149027176984870912 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.hi))) = N3.frac (7112174716828) 1099511627776 := root129_rup_cert (7112174716828 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082F04.g.lo = N3.frac (3556087358303) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7112174716606 : Int) * 549755813888 = (3556087358303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.lo))) = q11EdgeS000G010082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082F04.g.hi = N3.frac (1778043679207) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7112174716828 : Int) * 274877906944 = (1778043679207 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F04AtanValue.hi))) = q11EdgeS000G010082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082F04.l.lo = N3.frac (2124727137819) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124727137819 : Int) * 1099511627776 = (2124727137819 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.lo) = q11EdgeS000G010082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082F04.l.hi = N3.frac (2124727137851) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124727137851 : Int) * 1099511627776 = (2124727137851 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F04LogValue.hi) = q11EdgeS000G010082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082F04.a.lo = N3.frac (1724172844049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724172844049 : Int) * 1099511627776 = (1724172844049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082F04AtanValue.lo = q11EdgeS000G010082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082F04.a.hi = N3.frac (1724172844051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724172844051 : Int) * 1099511627776 = (1724172844051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082F04AtanValue.hi = q11EdgeS000G010082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082F04_exact : edge (q11EdgeS000G010082X + frequencyEdge 4) q11EdgeS000G010082Y = q11EdgeS000G010082F04 := by
  rw [q11EdgeS000G010082F04U_exact]
  exact q11EdgeS000G010082F04AtU_exact

end Li2Lean.P0.Q11Data
end
