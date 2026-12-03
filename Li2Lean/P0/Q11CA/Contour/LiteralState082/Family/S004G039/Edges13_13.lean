/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082F04U : Rat := ((43986908449530375165061 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082F04LogArgument : Rat := ((1991842097889320642639226738816491482995133721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082F04AtanArgument : Rat := ((43986908449530375165061 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082F04U_exact : q11EdgeS004G039082X + frequencyEdge 4 = q11EdgeS004G039082F04U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 2 + (9 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (43986908449530375165061 : Int) * 7173642109874103445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G039082X + frequencyEdge 4) = N3.frac (43986908449530375165061) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082F04U = N3.frac (43986908449530375165061) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43986908449530375165061 : Int) * 7173642109874103445000 = (43986908449530375165061 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X + frequencyEdge 4) = q11EdgeS004G039082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082F04LogArgument_exact : q11EdgeS004G039082F04U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082F04LogArgument := by
  have hBridge1 : q11EdgeS004G039082F04U = N3.frac (43986908449530375165061) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43986908449530375165061 : Int) * (43986908449530375165061 : Int) * (51461141120558978443111987842560868025000000 : Int) = (1934848114947366713259604238816491482995133721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082F04U * q11EdgeS004G039082F04U) = N3.frac (1934848114947366713259604238816491482995133721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04U ^ 2) = (q11EdgeS004G039082F04U * q11EdgeS004G039082F04U) := pow_two q11EdgeS004G039082F04U
  have hBridge8 : (q11EdgeS004G039082F04U ^ 2) = N3.frac (1934848114947366713259604238816491482995133721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1934848114947366713259604238816491482995133721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (1991842097889320642639226738816491482995133721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082F04U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (1991842097889320642639226738816491482995133721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082F04LogArgument = N3.frac (1991842097889320642639226738816491482995133721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1991842097889320642639226738816491482995133721 : Int) * 51461141120558978443111987842560868025000000 = (1991842097889320642639226738816491482995133721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082F04U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082F04AtanArgument_exact : q11EdgeS004G039082F04U / q11EdgeS004G039082Y = q11EdgeS004G039082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G039082F04U = N3.frac (43986908449530375165061) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43986908449530375165061 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (43986908449530375165061 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082F04U / q11EdgeS004G039082Y) = N3.frac (43986908449530375165061) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082F04AtanArgument = N3.frac (43986908449530375165061) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43986908449530375165061 : Int) * 7549435935350000000000 = (43986908449530375165061 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082F04U / q11EdgeS004G039082Y) = q11EdgeS004G039082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082F04LogK : Int := 5
def q11EdgeS004G039082F04LogDown : Rat := ((166239933335 : Rat) / 137438953472)
def q11EdgeS004G039082F04LogUp : Rat := ((1329919466681 : Rat) / 1099511627776)
def q11EdgeS004G039082F04LogY : Rat := ((28800979863 : Rat) / 303678886807)
theorem q11EdgeS004G039082F04LogK_exact : logRed q11EdgeS004G039082F04LogArgument = q11EdgeS004G039082F04LogK := by
  have hBridge1 : q11EdgeS004G039082F04LogArgument = N3.frac (1991842097889320642639226738816491482995133721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4127508233532944144066412008742266633583319 : Int) * 1991842097889320642639226738816491482995133721 + (159758304614260407773441920490224556643005352 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082F04LogArgument.num = (1991842097889320642639226738816491482995133721 : Int) ∧ q11EdgeS004G039082F04LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (-4127508233532944144066412008742266633583319) (159758304614260407773441920490224556643005352) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1991842097889320642639226738816491482995133721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1991842097889320642639226738816491482995133721 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1991842097889320642639226738816491482995133721 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1646756515857887310179583610961947776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1991842097889320642639226738816491482995133721 : Int) * 1 * (1646756515857887310179583610961947776800000000 : Int) = (1991842097889320642639226738816491482995133721 : Int) * 51461141120558978443111987842560868025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082F04LogArgument / pow2z (5 : Int)) = N3.frac (1991842097889320642639226738816491482995133721) (1646756515857887310179583610961947776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1646756515857887310179583610961947776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646756515857887310179583610961947776799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1991842097889320642639226738816491482995133721 : Int) * 3 ≤ (4 : Int) * 1646756515857887310179583610961947776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 611499769763587312800654227398316658214598837 rfl
  have hBridge42 : (q11EdgeS004G039082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1646756515857887310179583610961947776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646756515857887310179583610961947776799999999 rfl
  have hInt45 : (2 : Int) * 1646756515857887310179583610961947776800000000 ≤ (1991842097889320642639226738816491482995133721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2682013261952187307558512994525578895385401163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G039082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1991842097889320642639226738816491482995133721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G039082F04LogDown_exact : rdn (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK) = q11EdgeS004G039082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogArgument = N3.frac (1991842097889320642639226738816491482995133721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1646756515857887310179583610961947776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1991842097889320642639226738816491482995133721 : Int) * 1 * (1646756515857887310179583610961947776800000000 : Int) = (1991842097889320642639226738816491482995133721 : Int) * 51461141120558978443111987842560868025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK) = N3.frac (1991842097889320642639226738816491482995133721) (1646756515857887310179583610961947776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1646756515857887310179583610961947776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1329919466680 : Int) * 1646756515857887310179583610961947776800000000 ≤ (1991842097889320642639226738816491482995133721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513219449483013391082365125352024439497834496 rfl
  have hInt18 : (1991842097889320642639226738816491482995133721 : Int) * 1099511627776 < ((1329919466680 : Int)+1) * 1646756515857887310179583610961947776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133537066374873919097218485609923337302165503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK)) = N3.frac (1329919466680) 1099511627776 := root129_rdn_cert (1329919466680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F04LogDown = N3.frac (166239933335) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1329919466680 : Int) * 137438953472 = (166239933335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK)) = q11EdgeS004G039082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F04LogUp_exact : rup (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK) = q11EdgeS004G039082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G039082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogArgument = N3.frac (1991842097889320642639226738816491482995133721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1646756515857887310179583610961947776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1991842097889320642639226738816491482995133721 : Int) * 1 * (1646756515857887310179583610961947776800000000 : Int) = (1991842097889320642639226738816491482995133721 : Int) * 51461141120558978443111987842560868025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK) = N3.frac (1991842097889320642639226738816491482995133721) (1646756515857887310179583610961947776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1646756515857887310179583610961947776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1329919466681 : Int)-1) * 1646756515857887310179583610961947776800000000 < (1991842097889320642639226738816491482995133721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1513219449483013391082365125352024439497834495 rfl
  have hInt18 : (1991842097889320642639226738816491482995133721 : Int) * 1099511627776 ≤ (1329919466681 : Int) * 1646756515857887310179583610961947776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133537066374873919097218485609923337302165504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK)) = N3.frac (1329919466681) 1099511627776 := root129_rup_cert (1329919466681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F04LogUp = N3.frac (1329919466681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1329919466681 : Int) * 1099511627776 = (1329919466681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082F04LogArgument / pow2z q11EdgeS004G039082F04LogK)) = q11EdgeS004G039082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F04LogY_exact : logCoordinate q11EdgeS004G039082F04LogDown = q11EdgeS004G039082F04LogY := by
  have hBridge1 : q11EdgeS004G039082F04LogDown = N3.frac (166239933335) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((166239933335 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (28800979863 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082F04LogDown - (1 : Rat)) = N3.frac (28800979863) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((166239933335 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (303678886807 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082F04LogDown + (1 : Rat)) = N3.frac (303678886807) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28800979863 : Int) * 137438953472 * (303678886807 : Int) = (28800979863 : Int) * 137438953472 * (303678886807 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082F04LogDown - (1 : Rat)) / (q11EdgeS004G039082F04LogDown + (1 : Rat))) = N3.frac (28800979863) (303678886807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082F04LogDown = ((q11EdgeS004G039082F04LogDown - (1 : Rat)) / (q11EdgeS004G039082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082F04LogDown = N3.frac (28800979863) (303678886807) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt23 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28800979863 : Int) * 303678886807 = (28800979863 : Int) * 303678886807 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082F04LogDown = q11EdgeS004G039082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082F04LogH0 : Rat := ((2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068 : Rat) / 2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865)
def q11EdgeS004G039082F04LogH1 : Rat := ((27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361 : Rat) / 83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155)
def q11EdgeS004G039082F04LogH2 : Rat := ((60782585648194279863639016743961077276015293808857018993957643932022368 : Rat) / 301959238919421001316034256606005671838231982669804716553294030415250865)
def q11EdgeS004G039082F04LogH3 : Rat := ((94210859737156876269749810381453387462493425431 : Rat) / 654860989837625007737050741472083886200474404077)
def q11EdgeS004G039082F04LogH4 : Rat := ((1021894997185346288696660 : Rat) / 9129865762941533146869651)
def q11EdgeS004G039082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F04LogP1 : Rat := ((829496441068931498769 : Rat) / 92220866292338718655249)
def q11EdgeS004G039082F04LogP2 : Rat := ((688064345746023346808114313780540648515361 : Rat) / 8504688179709415684896762876260829690915252001)
def q11EdgeS004G039082F04LogP3 : Rat := ((570746926022749162682024331919264514898898500779492068449090609 : Rat) / 784309711479015587833855211963651095683719435505986276761802676403249)
def q11EdgeS004G039082F04LogP4 : Rat := ((473432543886903156509016865975844355420348610532963200732186552908766322053452960321 : Rat) / 72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001)
def q11EdgeS004G039082F04LogP5 : Rat := ((392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849 : Rat) / 6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249)
def q11EdgeS004G039082F04LogP6 : Rat := ((325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881 : Rat) / 615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001)
theorem q11EdgeS004G039082F04LogH6_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 6 0 = q11EdgeS004G039082F04LogH6 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082F04LogH5_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 5 1 = q11EdgeS004G039082F04LogH5 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829496441068931498769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 92220866292338718655249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH6)) = q11EdgeS004G039082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 5 0 q11EdgeS004G039082F04LogH6 q11EdgeS004G039082F04LogH5 q11EdgeS004G039082F04LogH6_exact hBridge32
theorem q11EdgeS004G039082F04LogH4_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 4 2 = q11EdgeS004G039082F04LogH4 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH4 = N3.frac (1021894997185346288696660) (9129865762941533146869651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1014429529215725905207739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829496441068931498769 : Int) * (1 : Int) * (1014429529215725905207739 : Int) = (829496441068931498769 : Int) * 92220866292338718655249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH5) = N3.frac (829496441068931498769) (1014429529215725905207739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1014429529215725905207739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9129865762941533146869651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1014429529215725905207739 + (829496441068931498769 : Int) * 9) * (9129865762941533146869651 : Int) = (1021894997185346288696660 : Int) * 9 * 1014429529215725905207739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH5)) = N3.frac (1021894997185346288696660) (9129865762941533146869651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9129865762941533146869651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9129865762941533146869651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1021894997185346288696660 : Int) * 9129865762941533146869651 = (1021894997185346288696660 : Int) * 9129865762941533146869651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH5)) = q11EdgeS004G039082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 4 1 q11EdgeS004G039082F04LogH5 q11EdgeS004G039082F04LogH4 q11EdgeS004G039082F04LogH5_exact hBridge32
theorem q11EdgeS004G039082F04LogH3_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 3 3 = q11EdgeS004G039082F04LogH3 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH3 = N3.frac (94210859737156876269749810381453387462493425431) (654860989837625007737050741472083886200474404077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F04LogH4 = N3.frac (1021894997185346288696660) (9129865762941533146869651) := rfl
  have hInt19 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9129865762941533146869651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93551569976803572533864391638869126600067772011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829496441068931498769 : Int) * (1021894997185346288696660 : Int) * (93551569976803572533864391638869126600067772011 : Int) = (94184251479043390840774106083465837489379060 : Int) * 92220866292338718655249 * 9129865762941533146869651 := rfl
  have hBridge23 : ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH4) = N3.frac (94184251479043390840774106083465837489379060) (93551569976803572533864391638869126600067772011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93551569976803572533864391638869126600067772011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (654860989837625007737050741472083886200474404077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93551569976803572533864391638869126600067772011 + (94184251479043390840774106083465837489379060 : Int) * 7) * (654860989837625007737050741472083886200474404077 : Int) = (94210859737156876269749810381453387462493425431 : Int) * 7 * 93551569976803572533864391638869126600067772011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH4)) = N3.frac (94210859737156876269749810381453387462493425431) (654860989837625007737050741472083886200474404077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654860989837625007737050741472083886200474404077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (654860989837625007737050741472083886200474404077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94210859737156876269749810381453387462493425431 : Int) * 654860989837625007737050741472083886200474404077 = (94210859737156876269749810381453387462493425431 : Int) * 654860989837625007737050741472083886200474404077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH4)) = q11EdgeS004G039082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 3 2 q11EdgeS004G039082F04LogH4 q11EdgeS004G039082F04LogH3 q11EdgeS004G039082F04LogH4_exact hBridge32
theorem q11EdgeS004G039082F04LogH2_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 2 4 = q11EdgeS004G039082F04LogH2 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH2 = N3.frac (60782585648194279863639016743961077276015293808857018993957643932022368) (301959238919421001316034256606005671838231982669804716553294030415250865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F04LogH3 = N3.frac (94210859737156876269749810381453387462493425431) (654860989837625007737050741472083886200474404077) := rfl
  have hInt19 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (654860989837625007737050741472083886200474404077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60391847783884200263206851321201134367646396533960943310658806083050173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829496441068931498769 : Int) * (94210859737156876269749810381453387462493425431 : Int) * (60391847783884200263206851321201134367646396533960943310658806083050173 : Int) = (78147572862015920086433084551988581673779454979215136659767569794439 : Int) * 92220866292338718655249 * 654860989837625007737050741472083886200474404077 := rfl
  have hBridge23 : ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH3) = N3.frac (78147572862015920086433084551988581673779454979215136659767569794439) (60391847783884200263206851321201134367646396533960943310658806083050173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60391847783884200263206851321201134367646396533960943310658806083050173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301959238919421001316034256606005671838231982669804716553294030415250865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60391847783884200263206851321201134367646396533960943310658806083050173 + (78147572862015920086433084551988581673779454979215136659767569794439 : Int) * 5) * (301959238919421001316034256606005671838231982669804716553294030415250865 : Int) = (60782585648194279863639016743961077276015293808857018993957643932022368 : Int) * 5 * 60391847783884200263206851321201134367646396533960943310658806083050173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH3)) = N3.frac (60782585648194279863639016743961077276015293808857018993957643932022368) (301959238919421001316034256606005671838231982669804716553294030415250865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301959238919421001316034256606005671838231982669804716553294030415250865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301959238919421001316034256606005671838231982669804716553294030415250865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60782585648194279863639016743961077276015293808857018993957643932022368 : Int) * 301959238919421001316034256606005671838231982669804716553294030415250865 = (60782585648194279863639016743961077276015293808857018993957643932022368 : Int) * 301959238919421001316034256606005671838231982669804716553294030415250865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH3)) = q11EdgeS004G039082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 2 3 q11EdgeS004G039082F04LogH3 q11EdgeS004G039082F04LogH2 q11EdgeS004G039082F04LogH3_exact hBridge32
theorem q11EdgeS004G039082F04LogH1_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 1 5 = q11EdgeS004G039082F04LogH1 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH1 = N3.frac (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361) (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F04LogH2 = N3.frac (60782585648194279863639016743961077276015293808857018993957643932022368) (301959238919421001316034256606005671838231982669804716553294030415250865) := rfl
  have hInt19 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301959238919421001316034256606005671838231982669804716553294030415250865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27846942598124285951769548999589522969446425163452434678047907197475000623025895658053784040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829496441068931498769 : Int) * (60782585648194279863639016743961077276015293808857018993957643932022368 : Int) * (27846942598124285951769548999589522969446425163452434678047907197475000623025895658053784040385 : Int) = (50418938474144667951231670767348396213527384262451793631767667072436801139530628179472464992 : Int) * 92220866292338718655249 * 301959238919421001316034256606005671838231982669804716553294030415250865 := rfl
  have hBridge23 : ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH2) = N3.frac (50418938474144667951231670767348396213527384262451793631767667072436801139530628179472464992) (27846942598124285951769548999589522969446425163452434678047907197475000623025895658053784040385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27846942598124285951769548999589522969446425163452434678047907197475000623025895658053784040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27846942598124285951769548999589522969446425163452434678047907197475000623025895658053784040385 + (50418938474144667951231670767348396213527384262451793631767667072436801139530628179472464992 : Int) * 3) * (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 : Int) = (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361 : Int) * 3 * 27846942598124285951769548999589522969446425163452434678047907197475000623025895658053784040385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH2)) = N3.frac (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361) (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361 : Int) * 83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 = (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361 : Int) * 83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH2)) = q11EdgeS004G039082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 1 4 q11EdgeS004G039082F04LogH2 q11EdgeS004G039082F04LogH1 q11EdgeS004G039082F04LogH2_exact hBridge32
theorem q11EdgeS004G039082F04LogH0_exact : hsum (q11EdgeS004G039082F04LogY ^ 2) 0 6 = q11EdgeS004G039082F04LogH0 := by
  have hBridge1 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt2 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge6 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge8 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F04LogH0 = N3.frac (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068) (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F04LogH1 = N3.frac (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361) (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155) := rfl
  have hInt19 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (829496441068931498769 : Int) * (27998199413546719955623244011891568158087007316239790058943210198692311026444487542592201435361 : Int) * (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) = (7741468923291749746274090364427882948091862729670840499564950054362345727250942194526063441492023739503862268190203 : Int) * 92220866292338718655249 * 83540827794372857855308646998768568908339275490357304034143721592425001869077686974161352121155 := rfl
  have hBridge23 : ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH1) = N3.frac (7741468923291749746274090364427882948091862729670840499564950054362345727250942194526063441492023739503862268190203) (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 + (7741468923291749746274090364427882948091862729670840499564950054362345727250942194526063441492023739503862268190203 : Int) * 1) * (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) = (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068 : Int) * 1 * 2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH1)) = N3.frac (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068) (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068 : Int) * 2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 = (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068 : Int) * 2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F04LogY ^ 2) * q11EdgeS004G039082F04LogH1)) = q11EdgeS004G039082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 0 5 q11EdgeS004G039082F04LogH1 q11EdgeS004G039082F04LogH0 q11EdgeS004G039082F04LogH1_exact hBridge32
theorem q11EdgeS004G039082F04LogP0_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F04LogP0 := by
  have hBridge1 : q11EdgeS004G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082F04LogP1_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F04LogP1 := by
  have hBridge1 : q11EdgeS004G039082F04LogP1 = N3.frac (829496441068931498769) (92220866292338718655249) := rfl
  have hBridge2 : q11EdgeS004G039082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt4 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge8 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge10 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (829496441068931498769 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 1 * 92220866292338718655249 := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogP0 * (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (829496441068931498769 : Int) * 92220866292338718655249 = (829496441068931498769 : Int) * 92220866292338718655249 := rfl
  have hBridge19 : (q11EdgeS004G039082F04LogP0 * (q11EdgeS004G039082F04LogY ^ 2)) = q11EdgeS004G039082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 0 q11EdgeS004G039082F04LogP0 q11EdgeS004G039082F04LogP1 q11EdgeS004G039082F04LogP0_exact hBridge19
theorem q11EdgeS004G039082F04LogP2_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F04LogP2 := by
  have hBridge1 : q11EdgeS004G039082F04LogP2 = N3.frac (688064345746023346808114313780540648515361) (8504688179709415684896762876260829690915252001) := rfl
  have hBridge2 : q11EdgeS004G039082F04LogP1 = N3.frac (829496441068931498769) (92220866292338718655249) := rfl
  have hBridge3 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt4 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge8 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge10 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge9.trans hBridge8
  have hInt11 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8504688179709415684896762876260829690915252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (829496441068931498769 : Int) * (829496441068931498769 : Int) * (8504688179709415684896762876260829690915252001 : Int) = (688064345746023346808114313780540648515361 : Int) * 92220866292338718655249 * 92220866292338718655249 := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogP1 * (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (688064345746023346808114313780540648515361) (8504688179709415684896762876260829690915252001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8504688179709415684896762876260829690915252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8504688179709415684896762876260829690915252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (688064345746023346808114313780540648515361 : Int) * 8504688179709415684896762876260829690915252001 = (688064345746023346808114313780540648515361 : Int) * 8504688179709415684896762876260829690915252001 := rfl
  have hBridge19 : (q11EdgeS004G039082F04LogP1 * (q11EdgeS004G039082F04LogY ^ 2)) = q11EdgeS004G039082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 1 q11EdgeS004G039082F04LogP1 q11EdgeS004G039082F04LogP2 q11EdgeS004G039082F04LogP1_exact hBridge19
theorem q11EdgeS004G039082F04LogP3_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F04LogP3 := by
  have hBridge1 : q11EdgeS004G039082F04LogP3 = N3.frac (570746926022749162682024331919264514898898500779492068449090609) (784309711479015587833855211963651095683719435505986276761802676403249) := rfl
  have hBridge2 : q11EdgeS004G039082F04LogP2 = N3.frac (688064345746023346808114313780540648515361) (8504688179709415684896762876260829690915252001) := rfl
  have hBridge3 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt4 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge8 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge10 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge9.trans hBridge8
  have hInt11 : (8504688179709415684896762876260829690915252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (784309711479015587833855211963651095683719435505986276761802676403249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688064345746023346808114313780540648515361 : Int) * (829496441068931498769 : Int) * (784309711479015587833855211963651095683719435505986276761802676403249 : Int) = (570746926022749162682024331919264514898898500779492068449090609 : Int) * 8504688179709415684896762876260829690915252001 * 92220866292338718655249 := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogP2 * (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (570746926022749162682024331919264514898898500779492068449090609) (784309711479015587833855211963651095683719435505986276761802676403249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (784309711479015587833855211963651095683719435505986276761802676403249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (784309711479015587833855211963651095683719435505986276761802676403249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570746926022749162682024331919264514898898500779492068449090609 : Int) * 784309711479015587833855211963651095683719435505986276761802676403249 = (570746926022749162682024331919264514898898500779492068449090609 : Int) * 784309711479015587833855211963651095683719435505986276761802676403249 := rfl
  have hBridge19 : (q11EdgeS004G039082F04LogP2 * (q11EdgeS004G039082F04LogY ^ 2)) = q11EdgeS004G039082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 2 q11EdgeS004G039082F04LogP2 q11EdgeS004G039082F04LogP3 q11EdgeS004G039082F04LogP2_exact hBridge19
theorem q11EdgeS004G039082F04LogP4_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F04LogP4 := by
  have hBridge1 : q11EdgeS004G039082F04LogP4 = N3.frac (473432543886903156509016865975844355420348610532963200732186552908766322053452960321) (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001) := rfl
  have hBridge2 : q11EdgeS004G039082F04LogP3 = N3.frac (570746926022749162682024331919264514898898500779492068449090609) (784309711479015587833855211963651095683719435505986276761802676403249) := rfl
  have hBridge3 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt4 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge8 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge10 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge9.trans hBridge8
  have hInt11 : (784309711479015587833855211963651095683719435505986276761802676403249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570746926022749162682024331919264514898898500779492068449090609 : Int) * (829496441068931498769 : Int) * (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 : Int) = (473432543886903156509016865975844355420348610532963200732186552908766322053452960321 : Int) * 784309711479015587833855211963651095683719435505986276761802676403249 * 92220866292338718655249 := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogP3 * (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (473432543886903156509016865975844355420348610532963200732186552908766322053452960321) (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473432543886903156509016865975844355420348610532963200732186552908766322053452960321 : Int) * 72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 = (473432543886903156509016865975844355420348610532963200732186552908766322053452960321 : Int) * 72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 := rfl
  have hBridge19 : (q11EdgeS004G039082F04LogP3 * (q11EdgeS004G039082F04LogY ^ 2)) = q11EdgeS004G039082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 3 q11EdgeS004G039082F04LogP3 q11EdgeS004G039082F04LogP4 q11EdgeS004G039082F04LogP3_exact hBridge19
theorem q11EdgeS004G039082F04LogP5_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F04LogP5 := by
  have hBridge1 : q11EdgeS004G039082F04LogP5 = N3.frac (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849) (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249) := rfl
  have hBridge2 : q11EdgeS004G039082F04LogP4 = N3.frac (473432543886903156509016865975844355420348610532963200732186552908766322053452960321) (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001) := rfl
  have hBridge3 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt4 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge8 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge10 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge9.trans hBridge8
  have hInt11 : (72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473432543886903156509016865975844355420348610532963200732186552908766322053452960321 : Int) * (829496441068931498769 : Int) * (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 : Int) = (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849 : Int) * 72329721034089054420180646752180579141419286138837492670254304409025975644223105605334504001 * 92220866292338718655249 := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogP4 * (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849) (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849 : Int) * 6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 = (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849 : Int) * 6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 := rfl
  have hBridge19 : (q11EdgeS004G039082F04LogP4 * (q11EdgeS004G039082F04LogY ^ 2)) = q11EdgeS004G039082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 4 q11EdgeS004G039082F04LogP4 q11EdgeS004G039082F04LogP5 q11EdgeS004G039082F04LogP4_exact hBridge19
theorem q11EdgeS004G039082F04LogP6_exact : (q11EdgeS004G039082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F04LogP6 := by
  have hBridge1 : q11EdgeS004G039082F04LogP6 = N3.frac (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881) (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001) := rfl
  have hBridge2 : q11EdgeS004G039082F04LogP5 = N3.frac (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849) (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249) := rfl
  have hBridge3 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hInt4 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge8 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge10 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge9.trans hBridge8
  have hInt11 : (6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392710610240396889652040078144060395225532384585781446915821153091072879114508021445119967847566417344849 : Int) * (829496441068931498769 : Int) * (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 : Int) = (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881 : Int) * 6670309532446886087547392964819842816515505851245016919458272833571662010013026754374670492196333451608039130151249 * 92220866292338718655249 := rfl
  have hBridge15 : (q11EdgeS004G039082F04LogP5 * (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881) (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881 : Int) * 615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 = (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881 : Int) * 615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 := rfl
  have hBridge19 : (q11EdgeS004G039082F04LogP5 * (q11EdgeS004G039082F04LogY ^ 2)) = q11EdgeS004G039082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04LogY ^ 2) 5 q11EdgeS004G039082F04LogP5 q11EdgeS004G039082F04LogP6 q11EdgeS004G039082F04LogP5_exact hBridge19
def q11EdgeS004G039082F04LogPositive : QI := ⟨((4019801520817 : Rat) / 1099511627776), ((4019801520819 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082F04LogPositive_exact : logPos q11EdgeS004G039082F04LogArgument q11EdgeS004G039082F04LogK = q11EdgeS004G039082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082F04LogArgument q11EdgeS004G039082F04LogK q11EdgeS004G039082F04LogDown q11EdgeS004G039082F04LogUp q11EdgeS004G039082F04LogY q11EdgeS004G039082F04LogH0 q11EdgeS004G039082F04LogP6 q11EdgeS004G039082F04LogPositive
    q11EdgeS004G039082F04LogDown_exact q11EdgeS004G039082F04LogUp_exact q11EdgeS004G039082F04LogY_exact q11EdgeS004G039082F04LogH0_exact q11EdgeS004G039082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F04LogDown = N3.frac (166239933335) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G039082F04LogUp = N3.frac (1329919466681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082F04LogY = N3.frac (28800979863) (303678886807) := rfl
  have hBridge7 : q11EdgeS004G039082F04LogH0 = N3.frac (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068) (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865) := rfl
  have hBridge8 : q11EdgeS004G039082F04LogP6 = N3.frac (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881) (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (166239933335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166239933334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (303678886807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303678886806 rfl
  have hInt15 : (0 : Int) * 303678886807 ≤ (28800979863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28800979863 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G039082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28800979863 : Int) * (2575810638915342893452020381820067367306561615459002354490999990979452219582266242628774202937080402608598927376421068 : Int) * (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) = (74185870342301954836051793573465331535099705634603476313764878354932385022959504325855998003164728131542190378011702600476953684 : Int) * 303678886807 * 2568069169992051143705746291455639484358469752729331513991435040925089873855015300434248139495588378869095065108230865 := rfl
  have hBridge21 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0) = N3.frac (74185870342301954836051793573465331535099705634603476313764878354932385022959504325855998003164728131542190378011702600476953684) (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (74185870342301954836051793573465331535099705634603476313764878354932385022959504325855998003164728131542190378011702600476953684 : Int) * (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) = (148371740684603909672103587146930663070199411269206952627529756709864770045919008651711996006329456263084380756023405200953907368 : Int) * 1 * 779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) = N3.frac (148371740684603909672103587146930663070199411269206952627529756709864770045919008651711996006329456263084380756023405200953907368) (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (186805553827183063761045782565014252777573781037293833993180442499610112003306822649419414499281287284207477101571064031404005478139036217508503978807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28800979863 : Int) * (325752053564417505340196130202981012613558468282299408465948501464542066758029085966249685637875686363414759259261199091990881 : Int) * (186805553827183063761045782565014252777573781037293833993180442499610112003306822649419414499281287284207477101571064031404005478139036217508503978807 : Int) = (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * 303678886807 * 615141723520296675746388128009923724079932694776772031850529815221439369741382847631110766327609944070416052029199389396601310751257756001 := rfl
  have hBridge31 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) = N3.frac (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303) (186805553827183063761045782565014252777573781037293833993180442499610112003306822649419414499281287284207477101571064031404005478139036217508503978807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (303678886807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28800979863 : Int) * (28800979863 : Int) * (92220866292338718655249 : Int) = (829496441068931498769 : Int) * 303678886807 * 303678886807 := rfl
  have hBridge36 : (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) = N3.frac (829496441068931498769) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G039082F04LogY ^ 2) = (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogY) := pow_two q11EdgeS004G039082F04LogY
  have hBridge38 : (q11EdgeS004G039082F04LogY ^ 2) = N3.frac (829496441068931498769) (92220866292338718655249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 92220866292338718655249 - (829496441068931498769 : Int) * 1) * (92220866292338718655249 : Int) = (91391369851269787156480 : Int) * 1 * 92220866292338718655249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2)) = N3.frac (91391369851269787156480) (92220866292338718655249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (186805553827183063761045782565014252777573781037293833993180442499610112003306822649419414499281287284207477101571064031404005478139036217508503978807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (92220866292338718655249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (185125299148373654538719517191983626831546807983265625356063680060022386697635093182428738534756373913620928091395398696172696058442719173964086640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (91391369851269787156480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * 92220866292338718655249 * (185125299148373654538719517191983626831546807983265625356063680060022386697635093182428738534756373913620928091395398696172696058442719173964086640640 : Int) = (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * 186805553827183063761045782565014252777573781037293833993180442499610112003306822649419414499281287284207477101571064031404005478139036217508503978807 * (91391369851269787156480 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))) = N3.frac (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303) (185125299148373654538719517191983626831546807983265625356063680060022386697635093182428738534756373913620928091395398696172696058442719173964086640640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (185125299148373654538719517191983626831546807983265625356063680060022386697635093182428738534756373913620928091395398696172696058442719173964086640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * (92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 : Int) = (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * 1 * 185125299148373654538719517191983626831546807983265625356063680060022386697635093182428738534756373913620928091395398696172696058442719173964086640640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2)))) = N3.frac (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303) (92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G039082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G039082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G039082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G039082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1329919466681 : Int) * 137438953472 - (166239933335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G039082F04LogUp - q11EdgeS004G039082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1329919466680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (166239933335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1329919466680 : Int) = (1 : Int) * 1099511627776 * (166239933335 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G039082F04LogUp - q11EdgeS004G039082F04LogDown) / q11EdgeS004G039082F04LogDown) = N3.frac (1) (1329919466680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((148371740684603909672103587146930663070199411269206952627529756709864770045919008651711996006329456263084380756023405200953907368 : Int) * 92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 - (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * 779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055) * (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 : Int) = (193712808976801493099816024703673062680008514326370029386755049954673609704526385813707462196051211964279815793692508189023580327980982844559962234019 : Int) * 779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 * 92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) = N3.frac (193712808976801493099816024703673062680008514326370029386755049954673609704526385813707462196051211964279815793692508189023580327980982844559962234019) (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G039082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((193712808976801493099816024703673062680008514326370029386755049954673609704526385813707462196051211964279815793692508189023580327980982844559962234019 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520) * (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 : Int) = (71000814165871080007832950781491371208787718426620596374898258823646332365680352205428739787297290920918062885564571894642313261822196213897244141845394799043110359 : Int) * 1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogK : Rat) * L2.lo)) = N3.frac (71000814165871080007832950781491371208787718426620596374898258823646332365680352205428739787297290920918062885564571894642313261822196213897244141845394799043110359) (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (203637829063211019992591468911181989514701488781592187891670048066024625367398602500671612388232011304983020900534938565789965664286991091360495304704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((148371740684603909672103587146930663070199411269206952627529756709864770045919008651711996006329456263084380756023405200953907368 : Int) * 92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 + (9381978335039685944627683710446582246854446445771629462564594511875302073214397398482253093686537953050012181342974591305663248260629303 : Int) * 779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055) * (203637829063211019992591468911181989514701488781592187891670048066024625367398602500671612388232011304983020900534938565789965664286991091360495304704 : Int) = (38742561795401579324637379558890974344327667827160165441712405160570006156757528491863635787763564306468183925731921691402625153797941487204339215737 : Int) * 779868386786562540359172218558417174232295583050823944146182938560583780368719100149825138700031129382452550947524736056358698055 * 92562649574186827269359758595991813415773403991632812678031840030011193348817546591214369267378186956810464045697699348086348029221359586982043320320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) = N3.frac (38742561795401579324637379558890974344327667827160165441712405160570006156757528491863635787763564306468183925731921691402625153797941487204339215737) (203637829063211019992591468911181989514701488781592187891670048066024625367398602500671612388232011304983020900534938565789965664286991091360495304704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (203637829063211019992591468911181989514701488781592187891670048066024625367398602500671612388232011304983020900534938565789965664286991091360495304704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1329919466680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38742561795401579324637379558890974344327667827160165441712405160570006156757528491863635787763564306468183925731921691402625153797941487204339215737 : Int) * 1329919466680 + (1 : Int) * 203637829063211019992591468911181989514701488781592187891670048066024625367398602500671612388232011304983020900534938565789965664286991091360495304704) * (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 : Int) = (193712808977773498729800055427163745955316091370967099993981120830498393381353558951055709306030175285674701949774940658748301209792700035105436377949 : Int) * 203637829063211019992591468911181989514701488781592187891670048066024625367398602500671612388232011304983020900534938565789965664286991091360495304704 * 1329919466680 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogUp - q11EdgeS004G039082F04LogDown) / q11EdgeS004G039082F04LogDown)) = N3.frac (193712808977773498729800055427163745955316091370967099993981120830498393381353558951055709306030175285674701949774940658748301209792700035105436377949) (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G039082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((193712808977773498729800055427163745955316091370967099993981120830498393381353558951055709306030175285674701949774940658748301209792700035105436377949 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520) * (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 : Int) = (71000814165889619544024413802771105987671125328311587210948170477076595663221377831401465898598025028582393872842332071345752905764554052617379321089191620204075561 : Int) * 1018189145316055099962957344555909947573507443907960939458350240330123126836993012503358061941160056524915104502674692828949828321434955456802476523520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogUp - q11EdgeS004G039082F04LogDown) / q11EdgeS004G039082F04LogDown)) + ((q11EdgeS004G039082F04LogK : Rat) * L2.hi)) = N3.frac (71000814165889619544024413802771105987671125328311587210948170477076595663221377831401465898598025028582393872842332071345752905764554052617379321089191620204075561) (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4019801520817 : Int) * 19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 ≤ (71000814165871080007832950781491371208787718426620596374898258823646332365680352205428739787297290920918062885564571894642313261822196213897244141845394799043110359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9943336172701667926364800583868498699559248825710309205859262461667792523047337210976237603467854032271795472357727267803953925158956536694515225254678022097731584 rfl
  have hInt114 : (71000814165871080007832950781491371208787718426620596374898258823646332365680352205428739787297290920918062885564571894642313261822196213897244141845394799043110359 : Int) * 1099511627776 < ((4019801520817 : Int)+1) * 19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9477080569929387904837846521461204585152730924121099093746111690136618923275924288492719571618359204058524971800344113363454604531499004092275174745321977902268415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogK : Rat) * L2.lo))) = N3.frac (4019801520817) 1099511627776 := root129_rdn_cert (4019801520817 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4019801520819 : Int)-1) * 19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 < (71000814165889619544024413802771105987671125328311587210948170477076595663221377831401465898598025028582393872842332071345752905764554052617379321089191620204075561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10907355046158182217354266850192949609661410175416404950354260689465885230525505727995987810153042031748713958747972415868270562117612433016296410561889384410382335 rfl
  have hInt118 : (71000814165889619544024413802771105987671125328311587210948170477076595663221377831401465898598025028582393872842332071345752905764554052617379321089191620204075561 : Int) * 1099511627776 ≤ (4019801520819 : Int) * 19420416742631055831202647105329703284711979749831408299605374151804411446323261499468957175086213236330320444158071381167408529690455540786790400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8513061696472873613848380255136753675050569574415003349251113462338526215797755771472969364933171204581606485410098965299137967572843107770493989438110615589617664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogUp - q11EdgeS004G039082F04LogDown) / q11EdgeS004G039082F04LogDown)) + ((q11EdgeS004G039082F04LogK : Rat) * L2.hi))) = N3.frac (4019801520819) 1099511627776 := root129_rup_cert (4019801520819 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G039082F04LogPositive.lo = N3.frac (4019801520817) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G039082F04LogPositive.hi = N3.frac (4019801520819) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4019801520817 : Int) * 1099511627776 = (4019801520817 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogK : Rat) * L2.lo))) = q11EdgeS004G039082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4019801520819 : Int) * 1099511627776 = (4019801520819 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F04LogY * q11EdgeS004G039082F04LogP6) / ((1 : Rat) - (q11EdgeS004G039082F04LogY ^ 2))))) + ((q11EdgeS004G039082F04LogUp - q11EdgeS004G039082F04LogDown) / q11EdgeS004G039082F04LogDown)) + ((q11EdgeS004G039082F04LogK : Rat) * L2.hi))) = q11EdgeS004G039082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G039082F04LogValue : QI := ⟨((4019801520817 : Rat) / 1099511627776), ((4019801520819 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082F04LogValue_exact : logI q11EdgeS004G039082F04LogArgument = q11EdgeS004G039082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082F04LogArgument q11EdgeS004G039082F04LogK q11EdgeS004G039082F04LogPositive q11EdgeS004G039082F04LogValue q11EdgeS004G039082F04LogK_exact q11EdgeS004G039082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F04LogArgument = N3.frac (1991842097889320642639226738816491482995133721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (1991842097889320642639226738816491482995133721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991842097889320642639226738816491482995133720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F04LogPositive.lo = N3.frac (4019801520817) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082F04LogPositive.hi = N3.frac (4019801520819) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082F04LogValue.lo = N3.frac (4019801520817) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082F04LogValue.hi = N3.frac (4019801520819) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4019801520817 : Int) * 1099511627776 = (4019801520817 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082F04LogPositive.lo = q11EdgeS004G039082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4019801520819 : Int) * 1099511627776 = (4019801520819 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082F04LogPositive.hi = q11EdgeS004G039082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082F04AtanMagnitude : Rat := ((43986908449530375165061 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082F04AtanReduced : Rat := ((7549435935350000000000 : Rat) / 43986908449530375165061)
def q11EdgeS004G039082F04AtanRatio : Rat := ((-13789164708130375165061 : Rat) / 183497069733471500660244)
def q11EdgeS004G039082F04AtanDown : Rat := ((-10328057933 : Rat) / 137438953472)
def q11EdgeS004G039082F04AtanUp : Rat := ((-82624463463 : Rat) / 1099511627776)
def q11EdgeS004G039082F04AtanIndex : Nat := 1
theorem q11EdgeS004G039082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082F04AtanArgument = q11EdgeS004G039082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082F04AtanArgument = N3.frac (43986908449530375165061) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (43986908449530375165061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43986908449530375165061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082F04AtanMagnitude = N3.frac (43986908449530375165061) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43986908449530375165061 : Int) * 7549435935350000000000 = (43986908449530375165061 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082F04AtanArgument = q11EdgeS004G039082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082F04AtanMagnitude = q11EdgeS004G039082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G039082F04AtanMagnitude = N3.frac (43986908449530375165061) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (43986908449530375165061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36437472514180375165060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (43986908449530375165061 : Int) = (7549435935350000000000 : Int) * 1 * (43986908449530375165061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082F04AtanMagnitude) = N3.frac (7549435935350000000000) (43986908449530375165061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082F04AtanReduced = N3.frac (7549435935350000000000) (43986908449530375165061) := rfl
  have hInt14 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 43986908449530375165061 = (7549435935350000000000 : Int) * 43986908449530375165061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082F04AtanMagnitude) = q11EdgeS004G039082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082F04AtanIndex_exact : atIdx q11EdgeS004G039082F04AtanReduced = q11EdgeS004G039082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G039082F04AtanReduced = N3.frac (7549435935350000000000) (43986908449530375165061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (43986908449530375165061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43986908449530375165060 rfl
  have hInt12 : (1 : Int) * 43986908449530375165061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16408579033269624834939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (43986908449530375165061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43986908449530375165060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7549435935350000000000 : Int) * 8 < (3 : Int) * 43986908449530375165061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71565237865791125495182 rfl
  have hBridge25 : q11EdgeS004G039082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G039082F04AtanIndex]
theorem q11EdgeS004G039082F04AtanRatio_exact : (q11EdgeS004G039082F04AtanReduced - (q11EdgeS004G039082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082F04AtanReduced * ((q11EdgeS004G039082F04AtanIndex : Rat) / 4)) = q11EdgeS004G039082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G039082F04AtanReduced = N3.frac (7549435935350000000000) (43986908449530375165061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G039082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G039082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175947633798121500660244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (1 : Int) * 43986908449530375165061) * (175947633798121500660244 : Int) = (-13789164708130375165061 : Int) * 43986908449530375165061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082F04AtanReduced - ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13789164708130375165061) (175947633798121500660244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (1 : Int) * (43986908449530375165061 : Int) = (1887358983837500000000 : Int) * 43986908449530375165061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082F04AtanReduced * ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1887358983837500000000) (43986908449530375165061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 43986908449530375165061 + (1887358983837500000000 : Int) * 1) * (43986908449530375165061 : Int) = (45874267433367875165061 : Int) * 1 * 43986908449530375165061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082F04AtanReduced * ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (45874267433367875165061) (43986908449530375165061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175947633798121500660244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43986908449530375165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183497069733471500660244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45874267433367875165061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-13789164708130375165061 : Int) * 43986908449530375165061 * (183497069733471500660244 : Int) = (-13789164708130375165061 : Int) * 175947633798121500660244 * (45874267433367875165061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F04AtanReduced - ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F04AtanReduced * ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-13789164708130375165061) (183497069733471500660244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082F04AtanRatio = N3.frac (-13789164708130375165061) (183497069733471500660244) := rfl
  have hInt35 : (183497069733471500660244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (183497069733471500660244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-13789164708130375165061 : Int) * 183497069733471500660244 = (-13789164708130375165061 : Int) * 183497069733471500660244 := rfl
  have hBridge38 : ((q11EdgeS004G039082F04AtanReduced - ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F04AtanReduced * ((q11EdgeS004G039082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082F04AtanDown_exact : rdn q11EdgeS004G039082F04AtanRatio = q11EdgeS004G039082F04AtanDown := by
  have hBridge1 : q11EdgeS004G039082F04AtanRatio = N3.frac (-13789164708130375165061) (183497069733471500660244) := rfl
  have hInt2 : 0 < (183497069733471500660244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82624463464 : Int) * 183497069733471500660244 ≤ (-13789164708130375165061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36475484821797462990880 rfl
  have hInt4 : (-13789164708130375165061 : Int) * 1099511627776 < ((-82624463464 : Int)+1) * 183497069733471500660244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147021584911674037669363 rfl
  have hBridge5 : (rdn q11EdgeS004G039082F04AtanRatio) = N3.frac (-82624463464) 1099511627776 := root129_rdn_cert (-82624463464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82624463464 : Int) * 137438953472 = (-10328057933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082F04AtanRatio) = q11EdgeS004G039082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082F04AtanUp_exact : rup q11EdgeS004G039082F04AtanRatio = q11EdgeS004G039082F04AtanUp := by
  have hBridge1 : q11EdgeS004G039082F04AtanRatio = N3.frac (-13789164708130375165061) (183497069733471500660244) := rfl
  have hInt2 : 0 < (183497069733471500660244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82624463463 : Int)-1) * 183497069733471500660244 < (-13789164708130375165061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36475484821797462990879 rfl
  have hInt4 : (-13789164708130375165061 : Int) * 1099511627776 ≤ (-82624463463 : Int) * 183497069733471500660244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147021584911674037669364 rfl
  have hBridge5 : (rup q11EdgeS004G039082F04AtanRatio) = N3.frac (-82624463463) 1099511627776 := root129_rup_cert (-82624463463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F04AtanUp = N3.frac (-82624463463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82624463463 : Int) * 1099511627776 = (-82624463463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082F04AtanRatio) = q11EdgeS004G039082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082F04AtanH0 : Rat := ((8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G039082F04AtanH1 : Rat := ((146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G039082F04AtanH2 : Rat := ((4652053082381142278288739460555996770300706315628958300861851404587997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G039082F04AtanH3 : Rat := ((35169948667910522929762861774230757717291933615 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G039082F04AtanH4 : Rat := ((206824106220257751310223 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G039082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F04AtanP1 : Rat := ((106668780667404232489 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G039082F04AtanP2 : Rat := ((11378228769070790938304396384231163135121 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G039082F04AtanP3 : Rat := ((1213701788951561041729935678829571229476558396931182005146169 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G039082F04AtanP4 : Rat := ((129464089921310206342604185393423213515951715045163478567939307999966969703684641 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G039082F04AtanP5 : Rat := ((13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G039082F04AtanP6 : Rat := ((1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G039082F04AtanH6_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 6 0 = q11EdgeS004G039082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082F04AtanH5_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 5 1 = q11EdgeS004G039082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106668780667404232489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH6)) = q11EdgeS004G039082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F04AtanDown ^ 2) 5 0 q11EdgeS004G039082F04AtanH6 q11EdgeS004G039082F04AtanH5 q11EdgeS004G039082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07d4dff6a333e3b4 : q11EdgeS004G039082F04AtanH4 = N3.frac (206824106220257751310223) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanH4_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 4 2 = q11EdgeS004G039082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH4 = N3.frac (206824106220257751310223) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_07d4dff6a333e3b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106668780667404232489 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-106668780667404232489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH5) = N3.frac (-106668780667404232489) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-106668780667404232489 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206824106220257751310223 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH5)) = N3.frac (206824106220257751310223) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206824106220257751310223 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206824106220257751310223 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH5)) = q11EdgeS004G039082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F04AtanDown ^ 2) 4 1 q11EdgeS004G039082F04AtanH5 q11EdgeS004G039082F04AtanH4 q11EdgeS004G039082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91db60de1eff062f : q11EdgeS004G039082F04AtanH3 = N3.frac (35169948667910522929762861774230757717291933615) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanH3_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 3 3 = q11EdgeS004G039082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH3 = N3.frac (35169948667910522929762861774230757717291933615) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_91db60de1eff062f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F04AtanH4 = N3.frac (206824106220257751310223) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_07d4dff6a333e3b4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-106668780667404232489 : Int) * (206824106220257751310223 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-22061675223140589489959424234892415454435047 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH4) = N3.frac (-22061675223140589489959424234892415454435047) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-22061675223140589489959424234892415454435047 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35169948667910522929762861774230757717291933615 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH4)) = N3.frac (35169948667910522929762861774230757717291933615) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35169948667910522929762861774230757717291933615 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35169948667910522929762861774230757717291933615 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH4)) = q11EdgeS004G039082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F04AtanDown ^ 2) 3 2 q11EdgeS004G039082F04AtanH4 q11EdgeS004G039082F04AtanH3 q11EdgeS004G039082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3b891d119cc6ec41 : q11EdgeS004G039082F04AtanH2 = N3.frac (4652053082381142278288739460555996770300706315628958300861851404587997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanH2_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 2 4 = q11EdgeS004G039082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH2 = N3.frac (4652053082381142278288739460555996770300706315628958300861851404587997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3b891d119cc6ec41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F04AtanH3 = N3.frac (35169948667910522929762861774230757717291933615) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_91db60de1eff062f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-106668780667404232489 : Int) * (35169948667910522929762861774230757717291933615 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3751535540541213227464180654030848781385791115239176297869814217735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH3) = N3.frac (-3751535540541213227464180654030848781385791115239176297869814217735) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3751535540541213227464180654030848781385791115239176297869814217735 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4652053082381142278288739460555996770300706315628958300861851404587997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH3)) = N3.frac (4652053082381142278288739460555996770300706315628958300861851404587997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4652053082381142278288739460555996770300706315628958300861851404587997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4652053082381142278288739460555996770300706315628958300861851404587997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH3)) = q11EdgeS004G039082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F04AtanDown ^ 2) 2 3 q11EdgeS004G039082F04AtanH3 q11EdgeS004G039082F04AtanH2 q11EdgeS004G039082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd18866d01dc5b5c : q11EdgeS004G039082F04AtanH1 = N3.frac (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanH1_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 1 5 = q11EdgeS004G039082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH1 = N3.frac (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bd18866d01dc5b5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F04AtanH2 = N3.frac (4652053082381142278288739460555996770300706315628958300861851404587997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3b891d119cc6ec41
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-106668780667404232489 : Int) * (4652053082381142278288739460555996770300706315628958300861851404587997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-496228829897635858776153276803771305175579489515341642940746537957977526532278751046834533 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH2) = N3.frac (-496228829897635858776153276803771305175579489515341642940746537957977526532278751046834533) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-496228829897635858776153276803771305175579489515341642940746537957977526532278751046834533 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH2)) = N3.frac (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH2)) = q11EdgeS004G039082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F04AtanDown ^ 2) 1 4 q11EdgeS004G039082F04AtanH2 q11EdgeS004G039082F04AtanH1 q11EdgeS004G039082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_366a17c27407d8e2 : q11EdgeS004G039082F04AtanH0 = N3.frac (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanH0_exact : hsum (-q11EdgeS004G039082F04AtanDown ^ 2) 0 6 = q11EdgeS004G039082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge8 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (-106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F04AtanH0 = N3.frac (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_366a17c27407d8e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F04AtanH1 = N3.frac (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bd18866d01dc5b5c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-106668780667404232489 : Int) * (146552305711748078493727269855248214695727295178244431449855642149811422550133589726567163547 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-15632555754268828313312642725816679397402622646952582150633907746466040012328369276310628499496935819795273878483 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH1) = N3.frac (-15632555754268828313312642725816679397402622646952582150633907746466040012328369276310628499496935819795273878483) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-15632555754268828313312642725816679397402622646952582150633907746466040012328369276310628499496935819795273878483 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH1)) = N3.frac (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F04AtanDown ^ 2)) * q11EdgeS004G039082F04AtanH1)) = q11EdgeS004G039082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F04AtanDown ^ 2) 0 5 q11EdgeS004G039082F04AtanH1 q11EdgeS004G039082F04AtanH0 q11EdgeS004G039082F04AtanH1_exact hBridge33
theorem q11EdgeS004G039082F04AtanP0_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_25b15504ba3b4c60 : q11EdgeS004G039082F04AtanP1 = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanP1_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP1 = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_25b15504ba3b4c60
  have hBridge2 : q11EdgeS004G039082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge10 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106668780667404232489 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04AtanP0 * (q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106668780667404232489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (106668780667404232489 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F04AtanP0 * (q11EdgeS004G039082F04AtanDown ^ 2)) = q11EdgeS004G039082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04AtanDown ^ 2) 0 q11EdgeS004G039082F04AtanP0 q11EdgeS004G039082F04AtanP1 q11EdgeS004G039082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_abb88ca7af7b0f55 : q11EdgeS004G039082F04AtanP2 = N3.frac (11378228769070790938304396384231163135121) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanP2_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP2 = N3.frac (11378228769070790938304396384231163135121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abb88ca7af7b0f55
  have hBridge2 : q11EdgeS004G039082F04AtanP1 = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_25b15504ba3b4c60
  have hBridge3 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge10 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106668780667404232489 : Int) * (106668780667404232489 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (11378228769070790938304396384231163135121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04AtanP1 * (q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (11378228769070790938304396384231163135121) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11378228769070790938304396384231163135121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (11378228769070790938304396384231163135121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F04AtanP1 * (q11EdgeS004G039082F04AtanDown ^ 2)) = q11EdgeS004G039082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04AtanDown ^ 2) 1 q11EdgeS004G039082F04AtanP1 q11EdgeS004G039082F04AtanP2 q11EdgeS004G039082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c5466bbdfda85000 : q11EdgeS004G039082F04AtanP3 = N3.frac (1213701788951561041729935678829571229476558396931182005146169) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanP3_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP3 = N3.frac (1213701788951561041729935678829571229476558396931182005146169) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c5466bbdfda85000
  have hBridge2 : q11EdgeS004G039082F04AtanP2 = N3.frac (11378228769070790938304396384231163135121) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abb88ca7af7b0f55
  have hBridge3 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge10 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11378228769070790938304396384231163135121 : Int) * (106668780667404232489 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1213701788951561041729935678829571229476558396931182005146169 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04AtanP2 * (q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (1213701788951561041729935678829571229476558396931182005146169) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1213701788951561041729935678829571229476558396931182005146169 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1213701788951561041729935678829571229476558396931182005146169 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F04AtanP2 * (q11EdgeS004G039082F04AtanDown ^ 2)) = q11EdgeS004G039082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04AtanDown ^ 2) 2 q11EdgeS004G039082F04AtanP2 q11EdgeS004G039082F04AtanP3 q11EdgeS004G039082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6ee0f5a27dcbb70 : q11EdgeS004G039082F04AtanP4 = N3.frac (129464089921310206342604185393423213515951715045163478567939307999966969703684641) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanP4_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP4 = N3.frac (129464089921310206342604185393423213515951715045163478567939307999966969703684641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c6ee0f5a27dcbb70
  have hBridge2 : q11EdgeS004G039082F04AtanP3 = N3.frac (1213701788951561041729935678829571229476558396931182005146169) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c5466bbdfda85000
  have hBridge3 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge10 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1213701788951561041729935678829571229476558396931182005146169 : Int) * (106668780667404232489 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (129464089921310206342604185393423213515951715045163478567939307999966969703684641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04AtanP3 * (q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (129464089921310206342604185393423213515951715045163478567939307999966969703684641) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129464089921310206342604185393423213515951715045163478567939307999966969703684641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (129464089921310206342604185393423213515951715045163478567939307999966969703684641 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F04AtanP3 * (q11EdgeS004G039082F04AtanDown ^ 2)) = q11EdgeS004G039082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04AtanDown ^ 2) 3 q11EdgeS004G039082F04AtanP3 q11EdgeS004G039082F04AtanP4 q11EdgeS004G039082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_13fc1ea4f7bc5c45 : q11EdgeS004G039082F04AtanP5 = N3.frac (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanP5_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP5 = N3.frac (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_13fc1ea4f7bc5c45
  have hBridge2 : q11EdgeS004G039082F04AtanP4 = N3.frac (129464089921310206342604185393423213515951715045163478567939307999966969703684641) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c6ee0f5a27dcbb70
  have hBridge3 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge10 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129464089921310206342604185393423213515951715045163478567939307999966969703684641 : Int) * (106668780667404232489 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04AtanP4 * (q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F04AtanP4 * (q11EdgeS004G039082F04AtanDown ^ 2)) = q11EdgeS004G039082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04AtanDown ^ 2) 4 q11EdgeS004G039082F04AtanP4 q11EdgeS004G039082F04AtanP5 q11EdgeS004G039082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_541a5b922260475b : q11EdgeS004G039082F04AtanP6 = N3.frac (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanP6_exact : (q11EdgeS004G039082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G039082F04AtanP6 = N3.frac (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_541a5b922260475b
  have hBridge2 : q11EdgeS004G039082F04AtanP5 = N3.frac (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_13fc1ea4f7bc5c45
  have hBridge3 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10328057933 : Int) * (-10328057933 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (106668780667404232489 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F04AtanDown ^ 2) = (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanDown) := pow_two q11EdgeS004G039082F04AtanDown
  have hBridge10 : (q11EdgeS004G039082F04AtanDown ^ 2) = N3.frac (106668780667404232489) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13809776612121337280932769148178240343442764307744958697498798483569651396640735212646743581902501449 : Int) * (106668780667404232489 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F04AtanP5 * (q11EdgeS004G039082F04AtanDown ^ 2)) = N3.frac (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F04AtanP5 * (q11EdgeS004G039082F04AtanDown ^ 2)) = q11EdgeS004G039082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F04AtanDown ^ 2) 5 q11EdgeS004G039082F04AtanP5 q11EdgeS004G039082F04AtanP6 q11EdgeS004G039082F04AtanP5_exact hBridge19
def q11EdgeS004G039082F04AtanSeries : QI := ⟨((-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117 : Rat) / (45045 * 2 ^ 481)), ((-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G039082F04AtanShifted : QI := ⟨((4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G039082F04AtanPositive : QI := ⟨((37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G039082F04AtanValue : QI := ⟨((1540221399083 : Rat) / 1099511627776), ((1540221399085 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2a694e0d4e676b2a : q11EdgeS004G039082F04AtanSeries.lo = N3.frac (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f54a0c1a757da81 : q11EdgeS004G039082F04AtanSeries.hi = N3.frac (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanSeries_exact : atser q11EdgeS004G039082F04AtanRatio = q11EdgeS004G039082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082F04AtanRatio q11EdgeS004G039082F04AtanDown q11EdgeS004G039082F04AtanUp q11EdgeS004G039082F04AtanH0 q11EdgeS004G039082F04AtanP6 q11EdgeS004G039082F04AtanSeries
    q11EdgeS004G039082F04AtanDown_exact q11EdgeS004G039082F04AtanUp_exact q11EdgeS004G039082F04AtanH0_exact q11EdgeS004G039082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F04AtanDown = N3.frac (-10328057933) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G039082F04AtanUp = N3.frac (-82624463463) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082F04AtanH0 = N3.frac (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_366a17c27407d8e2
  have hBridge7 : q11EdgeS004G039082F04AtanP6 = N3.frac (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_541a5b922260475b
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10328057933 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10328057932 rfl
  have hBridge11 : q11EdgeS004G039082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-10328057933 : Int) * (8317372294740535277555026831578237387655899170087591650298147625805256734538320725483847609609403985529995130565677 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-85902302910409399550018551711909469561736705697871267248726345401903097330250178461331767567789491864154883417690211117365641 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanH0) = N3.frac (-85902302910409399550018551711909469561736705697871267248726345401903097330250178461331767567789491864154883417690211117365641) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G039082F04AtanDown) = N3.frac (10328057933) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10328057933) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10328057933 : Int) * (1473072032504219620382999509179049087331137477520693172123633443571415485431443590784365506323546015077887909999055376561 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) = N3.frac (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) / (13 : Rat)) = N3.frac (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-85902302910409399550018551711909469561736705697871267248726345401903097330250178461331767567789491864154883417690211117365641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanH0) - (((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) / (13 : Rat))) = N3.frac (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-85902302910409399550018551711909469561736705697871267248726345401903097330250178461331767567789491864154883417690211117365641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (15213973291185639306270886579111784243806764222621204288010426843661865556349266905442471859956461085715717841750533904397138308413 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-21094432115402459326603805838805256075270657848728902446645591043753327676582439894840228390198892197732706754259270458320941301278176773724438344027 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanH0) + (((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) / (13 : Rat))) = N3.frac (-21094432115402459326603805838805256075270657848728902446645591043753327676582439894840228390198892197732706754259270458320941301278176773724438344027) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-82624463463 : Int) * 137438953472 - (-10328057933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G039082F04AtanUp - q11EdgeS004G039082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-21094432115402459326603805838805256075270657848728902446645591043753327676582439894840228390198892197732706754259270458320941301278176773724438344027 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanH0) + (((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F04AtanUp - q11EdgeS004G039082F04AtanDown)) = N3.frac (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G039082F04AtanSeries.lo = N3.frac (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a694e0d4e676b2a
  have hBridge53 : q11EdgeS004G039082F04AtanSeries.hi = N3.frac (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1f54a0c1a757da81
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanH0) - (((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) / (13 : Rat))) = q11EdgeS004G039082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G039082F04AtanDown * q11EdgeS004G039082F04AtanH0) + (((-q11EdgeS004G039082F04AtanDown) * q11EdgeS004G039082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F04AtanUp - q11EdgeS004G039082F04AtanDown)) = q11EdgeS004G039082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5919037adbf59e31 : q11EdgeS004G039082F04AtanShifted.lo = N3.frac (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc16bfdc4c771776 : q11EdgeS004G039082F04AtanShifted.hi = N3.frac (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanShifted_exact : atanS q11EdgeS004G039082F04AtanReduced = q11EdgeS004G039082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082F04AtanReduced q11EdgeS004G039082F04AtanRatio q11EdgeS004G039082F04AtanIndex q11EdgeS004G039082F04AtanSeries q11EdgeS004G039082F04AtanShifted
    q11EdgeS004G039082F04AtanIndex_exact q11EdgeS004G039082F04AtanRatio_exact q11EdgeS004G039082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082F04AtanSeries.lo = N3.frac (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a694e0d4e676b2a
  have hBridge9 : q11EdgeS004G039082F04AtanSeries.hi = N3.frac (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1f54a0c1a757da81
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-21094432115402564759438713755285648532514651093393712027521653808699043588840466471568533890618546914062696252534594468245584632478134245892915646117 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G039082F04AtanSeries.lo) = N3.frac (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-21094432115146674558354621367049050677408820628026091703738089152930048567034846951613134566322108792424882693238297428744736145145238757080993444187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G039082F04AtanSeries.hi) = N3.frac (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082F04AtanShifted.lo = N3.frac (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5919037adbf59e31
  have hBridge21 : q11EdgeS004G039082F04AtanShifted.hi = N3.frac (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc16bfdc4c771776
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G039082F04AtanSeries.lo) = q11EdgeS004G039082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G039082F04AtanSeries.hi) = q11EdgeS004G039082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51d0bb8c20e5b571 : q11EdgeS004G039082F04AtanPositive.lo = N3.frac (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d641abd3d303de43 : q11EdgeS004G039082F04AtanPositive.hi = N3.frac (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G039082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F04AtanPositive_exact : atanP q11EdgeS004G039082F04AtanMagnitude = q11EdgeS004G039082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082F04AtanMagnitude q11EdgeS004G039082F04AtanReduced q11EdgeS004G039082F04AtanShifted q11EdgeS004G039082F04AtanPositive
    q11EdgeS004G039082F04AtanReduced_exact q11EdgeS004G039082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F04AtanMagnitude = N3.frac (43986908449530375165061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (43986908449530375165061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36437472514180375165060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082F04AtanShifted.lo = N3.frac (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5919037adbf59e31
  have hBridge24 : q11EdgeS004G039082F04AtanShifted.hi = N3.frac (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc16bfdc4c771776
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4558845255694719533716402207154655444271279487051637240185668915447739639099157972194849949835455789441251746630123856135689073512505318842026321400685967591963541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F04AtanShifted.hi) = N3.frac (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4558845255670315942403367287222048429104408735267145412339776288769809806281372478254429913119282284509697876148034143719571776932920192525457563562637589291631723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F04AtanShifted.lo) = N3.frac (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082F04AtanPositive.lo = N3.frac (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51d0bb8c20e5b571
  have hBridge46 : q11EdgeS004G039082F04AtanPositive.hi = N3.frac (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d641abd3d303de43
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F04AtanShifted.hi) = q11EdgeS004G039082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F04AtanShifted.lo) = q11EdgeS004G039082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082F04AtanValue_exact : atanI q11EdgeS004G039082F04AtanArgument = q11EdgeS004G039082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082F04AtanArgument q11EdgeS004G039082F04AtanMagnitude q11EdgeS004G039082F04AtanPositive q11EdgeS004G039082F04AtanValue
    q11EdgeS004G039082F04AtanMagnitude_exact q11EdgeS004G039082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F04AtanArgument = N3.frac (43986908449530375165061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (43986908449530375165061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43986908449530375165061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F04AtanPositive.lo = N3.frac (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51d0bb8c20e5b571
  have hBridge10 : q11EdgeS004G039082F04AtanPositive.hi = N3.frac (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d641abd3d303de43
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1540221399083 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3860075042032851074745651270997178710972534973116877186882519471135339308147429889425564065689962979701700554666153906883950672460710855497243736928423523337109504 rfl
  have hInt13 : (37571446763698257065426907638713476037948321995763280155054562368290030995852839031557127854841492775963997547055819800483929514097610210048836324782063744111772779 : Int) * 1099511627776 < ((1540221399083 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22960901873132834590877831855840203842594512782380793080308552086162342495581883457116639534715729281211080991423735872841210701530977073965540263071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS004G039082F04AtanPositive.lo) = N3.frac (1540221399083) 1099511627776 := root129_rdn_cert (1540221399083 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1540221399085 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3871130682492323323634446144346706613776157417024813518068215131507390426339882332897541903337131626404809320146801433652932064168304256682798279050480458705928191 rfl
  have hInt17 : (37571446763722660656874047443221911481443310163181958895668290233745449180006579883284036300576312847628262435539937974204610718407644785264030889490070562059418517 : Int) * 1099511627776 ≤ (1540221399085 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22949846232673362341989036982490675939790890338472856749122856425790291377389431013644661697068560634507972225943088346072229309823383672779985720949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS004G039082F04AtanPositive.hi) = N3.frac (1540221399085) 1099511627776 := root129_rup_cert (1540221399085 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082F04AtanValue.lo = N3.frac (1540221399083) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082F04AtanValue.hi = N3.frac (1540221399085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1540221399083 : Int) * 1099511627776 = (1540221399083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082F04AtanPositive.lo) = q11EdgeS004G039082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1540221399085 : Int) * 1099511627776 = (1540221399085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082F04AtanPositive.hi) = q11EdgeS004G039082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082F04 : EV := ⟨⟨((7203175934587 : Rat) / 1099511627776), ((1800793983649 : Rat) / 274877906944)⟩, ⟨((4019801520817 : Rat) / 2199023255552), ((4019801520819 : Rat) / 2199023255552)⟩, ⟨((1540221399083 : Rat) / 1099511627776), ((1540221399085 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082F04AtU_exact : edge q11EdgeS004G039082F04U q11EdgeS004G039082Y = q11EdgeS004G039082F04 := by
  refine q11Edge082_exact q11EdgeS004G039082F04U q11EdgeS004G039082Y q11EdgeS004G039082F04LogArgument q11EdgeS004G039082F04AtanArgument q11EdgeS004G039082F04LogValue q11EdgeS004G039082F04AtanValue q11EdgeS004G039082F04
    q11EdgeS004G039082F04LogArgument_exact q11EdgeS004G039082F04AtanArgument_exact q11EdgeS004G039082F04LogValue_exact q11EdgeS004G039082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F04U = N3.frac (43986908449530375165061) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (43986908449530375165061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43986908449530375165061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082F04LogValue.lo = N3.frac (4019801520817) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082F04LogValue.hi = N3.frac (4019801520819) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4019801520817 : Int) * (2199023255552 : Int) = (4019801520817 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) = N3.frac (4019801520817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4019801520819 : Int) * (2199023255552 : Int) = (4019801520819 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) = N3.frac (4019801520819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082F04AtanValue.lo = N3.frac (1540221399083) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082F04AtanValue.hi = N3.frac (1540221399085) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4019801520817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1820778265265 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) - (1 : Rat)) = N3.frac (1820778265265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (43986908449530375165061 : Int) * (1820778265265 : Int) * (3155001165324053808496223715328000 : Int) = (16018081372221257459392881123581233 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) - (1 : Rat))) = N3.frac (16018081372221257459392881123581233) (3155001165324053808496223715328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (1540221399083 : Int) * (12324223302047085189438373888 : Int) = (18168441841612896464506328125 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.lo) = N3.frac (18168441841612896464506328125) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3155001165324053808496223715328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((16018081372221257459392881123581233 : Int) * 12324223302047085189438373888 + (18168441841612896464506328125 : Int) * 3155001165324053808496223715328000) * (3155001165324053808496223715328000 : Int) = (20669202483674158954306501123581233 : Int) * 3155001165324053808496223715328000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.lo)) = N3.frac (20669202483674158954306501123581233) (3155001165324053808496223715328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4019801520819 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1820778265267 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) - (1 : Rat)) = N3.frac (1820778265267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (43986908449530375165061 : Int) * (1820778265267 : Int) * (15775005826620269042481118576640000 : Int) = (80090406861194261113863466368236287 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) - (1 : Rat))) = N3.frac (80090406861194261113863466368236287) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (1540221399085 : Int) * (12324223302047085189438373888 : Int) = (18168441841636488451804296875 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.hi) = N3.frac (18168441841636488451804296875) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((80090406861194261113863466368236287 : Int) * 12324223302047085189438373888 + (18168441841636488451804296875 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (103346012418488966332172966368236287 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.hi)) = N3.frac (103346012418488966332172966368236287) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3155001165324053808496223715328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7203175934587 : Int) * 3155001165324053808496223715328000 ≤ (20669202483674158954306501123581233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151188311044073889974597145591808 rfl
  have hInt80 : (20669202483674158954306501123581233 : Int) * 1099511627776 < ((7203175934587 : Int)+1) * 3155001165324053808496223715328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3003812854279979918521626569736191 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.lo))) = N3.frac (7203175934587) 1099511627776 := root129_rdn_cert (7203175934587 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7203175934596 : Int)-1) * 15775005826620269042481118576640000 < (103346012418488966332172966368236287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4486899938881509792134806699507711 rfl
  have hInt84 : (103346012418488966332172966368236287 : Int) * 1099511627776 ≤ (7203175934596 : Int) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11288105887738759250346311877132288 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.hi))) = N3.frac (7203175934596) 1099511627776 := root129_rup_cert (7203175934596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082F04.g.lo = N3.frac (7203175934587) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7203175934587 : Int) * 1099511627776 = (7203175934587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.lo))) = q11EdgeS004G039082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082F04.g.hi = N3.frac (1800793983649) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7203175934596 : Int) * 274877906944 = (1800793983649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F04AtanValue.hi))) = q11EdgeS004G039082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082F04.l.lo = N3.frac (4019801520817) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4019801520817 : Int) * 2199023255552 = (4019801520817 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.lo) = q11EdgeS004G039082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082F04.l.hi = N3.frac (4019801520819) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4019801520819 : Int) * 2199023255552 = (4019801520819 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F04LogValue.hi) = q11EdgeS004G039082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082F04.a.lo = N3.frac (1540221399083) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1540221399083 : Int) * 1099511627776 = (1540221399083 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082F04AtanValue.lo = q11EdgeS004G039082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082F04.a.hi = N3.frac (1540221399085) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1540221399085 : Int) * 1099511627776 = (1540221399085 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082F04AtanValue.hi = q11EdgeS004G039082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082F04_exact : edge (q11EdgeS004G039082X + frequencyEdge 4) q11EdgeS004G039082Y = q11EdgeS004G039082F04 := by
  rw [q11EdgeS004G039082F04U_exact]
  exact q11EdgeS004G039082F04AtU_exact

end Li2Lean.P0.Q11Data
end
