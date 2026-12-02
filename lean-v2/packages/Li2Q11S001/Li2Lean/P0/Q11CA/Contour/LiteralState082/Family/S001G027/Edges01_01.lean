/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G027.Coordinates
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
def q11EdgeS001G027082P01U : Rat := ((317185902234037589927 : Rat) / 156669550201756302500)
def q11EdgeS001G027082P01LogArgument : Rat := ((100950672078056424983740874306838611865329 : Rat) / 24545347960420638285383355598471506250000)
def q11EdgeS001G027082P01AtanArgument : Rat := ((317185902234037589927 : Rat) / 18541183943750000000)
theorem q11EdgeS001G027082P01U_exact : q11EdgeS001G027082X - pinnedEdge 1 = q11EdgeS001G027082P01U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (12 : Int) * 313339100403512605000) * (156669550201756302500 : Int) = (317185902234037589927 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 1) = N3.frac (317185902234037589927) (156669550201756302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P01U = N3.frac (317185902234037589927) (156669550201756302500) := rfl
  have hInt9 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317185902234037589927 : Int) * 156669550201756302500 = (317185902234037589927 : Int) * 156669550201756302500 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 1) = q11EdgeS001G027082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P01LogArgument_exact : q11EdgeS001G027082P01U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P01LogArgument := by
  have hBridge1 : q11EdgeS001G027082P01U = N3.frac (317185902234037589927) (156669550201756302500) := rfl
  have hInt2 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317185902234037589927 : Int) * (317185902234037589927 : Int) * (24545347960420638285383355598471506250000 : Int) = (100606896576020452180576811806838611865329 : Int) * 156669550201756302500 * 156669550201756302500 := rfl
  have hBridge6 : (q11EdgeS001G027082P01U * q11EdgeS001G027082P01U) = N3.frac (100606896576020452180576811806838611865329) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01U ^ 2) = (q11EdgeS001G027082P01U * q11EdgeS001G027082P01U) := pow_two q11EdgeS001G027082P01U
  have hBridge8 : (q11EdgeS001G027082P01U ^ 2) = N3.frac (100606896576020452180576811806838611865329) (24545347960420638285383355598471506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100606896576020452180576811806838611865329 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 24545347960420638285383355598471506250000) * (24545347960420638285383355598471506250000 : Int) = (100950672078056424983740874306838611865329 : Int) * 24545347960420638285383355598471506250000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P01U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (100950672078056424983740874306838611865329) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P01LogArgument = N3.frac (100950672078056424983740874306838611865329) (24545347960420638285383355598471506250000) := rfl
  have hInt23 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100950672078056424983740874306838611865329 : Int) * 24545347960420638285383355598471506250000 = (100950672078056424983740874306838611865329 : Int) * 24545347960420638285383355598471506250000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P01U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P01AtanArgument_exact : q11EdgeS001G027082P01U / q11EdgeS001G027082Y = q11EdgeS001G027082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P01U = N3.frac (317185902234037589927) (156669550201756302500) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18541183943750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317185902234037589927 : Int) * 62667820080702521 * (18541183943750000000 : Int) = (317185902234037589927 : Int) * 156669550201756302500 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P01U / q11EdgeS001G027082Y) = N3.frac (317185902234037589927) (18541183943750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P01AtanArgument = N3.frac (317185902234037589927) (18541183943750000000) := rfl
  have hInt10 : (18541183943750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18541183943750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317185902234037589927 : Int) * 18541183943750000000 = (317185902234037589927 : Int) * 18541183943750000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P01U / q11EdgeS001G027082Y) = q11EdgeS001G027082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P01LogK : Int := 2
def q11EdgeS001G027082P01LogDown : Rat := ((1130524182837 : Rat) / 1099511627776)
def q11EdgeS001G027082P01LogUp : Rat := ((565262091419 : Rat) / 549755813888)
def q11EdgeS001G027082P01LogY : Rat := ((31012555061 : Rat) / 2230035810613)
theorem q11EdgeS001G027082P01LogK_exact : logRed q11EdgeS001G027082P01LogArgument = q11EdgeS001G027082P01LogK := by
  have hBridge1 : q11EdgeS001G027082P01LogArgument = N3.frac (100950672078056424983740874306838611865329) (24545347960420638285383355598471506250000) := rfl
  have hInt2 : (24545347960420638285383355598471506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9198695612419719318360370890038506821231 : Int) * 100950672078056424983740874306838611865329 + (37832607050942196636819523250002139679880 : Int) * 24545347960420638285383355598471506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P01LogArgument.num = (100950672078056424983740874306838611865329 : Int) ∧ q11EdgeS001G027082P01LogArgument.den = (24545347960420638285383355598471506250000 : Nat) := N3.canonical hInt2 (-9198695612419719318360370890038506821231) (37832607050942196636819523250002139679880) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100950672078056424983740874306838611865329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100950672078056424983740874306838611865329 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100950672078056424983740874306838611865329 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24545347960420638285383355598471506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24545347960420638285383355598471506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24545347960420638285383355598471506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100950672078056424983740874306838611865329 : Int) * 1 * (98181391841682553141533422393886025000000 : Int) = (100950672078056424983740874306838611865329 : Int) * 24545347960420638285383355598471506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P01LogArgument / pow2z (2 : Int)) = N3.frac (100950672078056424983740874306838611865329) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100950672078056424983740874306838611865329 : Int) * 3 ≤ (4 : Int) * 98181391841682553141533422393886025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89873551132560937614911066655028264404013 rfl
  have hBridge42 : (q11EdgeS001G027082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt45 : (2 : Int) * 98181391841682553141533422393886025000000 ≤ (100950672078056424983740874306838611865329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106489232550804168668155778132743785595987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100950672078056424983740874306838611865329 : Int) - (Nat.log2 24545347960420638285383355598471506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G027082P01LogDown_exact : rdn (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK) = q11EdgeS001G027082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogArgument = N3.frac (100950672078056424983740874306838611865329) (24545347960420638285383355598471506250000) := rfl
  have hInt10 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100950672078056424983740874306838611865329 : Int) * 1 * (98181391841682553141533422393886025000000 : Int) = (100950672078056424983740874306838611865329 : Int) * 24545347960420638285383355598471506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK) = N3.frac (100950672078056424983740874306838611865329) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98181391841682553141533422393886025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130524182837 : Int) * 98181391841682553141533422393886025000000 ≤ (100950672078056424983740874306838611865329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7545498756263485925583062537003562778304 rfl
  have hInt18 : (100950672078056424983740874306838611865329 : Int) * 1099511627776 < ((1130524182837 : Int)+1) * 98181391841682553141533422393886025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90635893085419067215950359856882462221695 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK)) = N3.frac (1130524182837) 1099511627776 := root129_rdn_cert (1130524182837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P01LogDown = N3.frac (1130524182837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130524182837 : Int) * 1099511627776 = (1130524182837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK)) = q11EdgeS001G027082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P01LogUp_exact : rup (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK) = q11EdgeS001G027082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogArgument = N3.frac (100950672078056424983740874306838611865329) (24545347960420638285383355598471506250000) := rfl
  have hInt10 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100950672078056424983740874306838611865329 : Int) * 1 * (98181391841682553141533422393886025000000 : Int) = (100950672078056424983740874306838611865329 : Int) * 24545347960420638285383355598471506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK) = N3.frac (100950672078056424983740874306838611865329) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98181391841682553141533422393886025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130524182838 : Int)-1) * 98181391841682553141533422393886025000000 < (100950672078056424983740874306838611865329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7545498756263485925583062537003562778303 rfl
  have hInt18 : (100950672078056424983740874306838611865329 : Int) * 1099511627776 ≤ (1130524182838 : Int) * 98181391841682553141533422393886025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90635893085419067215950359856882462221696 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK)) = N3.frac (1130524182838) 1099511627776 := root129_rup_cert (1130524182838 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P01LogUp = N3.frac (565262091419) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130524182838 : Int) * 549755813888 = (565262091419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P01LogArgument / pow2z q11EdgeS001G027082P01LogK)) = q11EdgeS001G027082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P01LogY_exact : logCoordinate q11EdgeS001G027082P01LogDown = q11EdgeS001G027082P01LogY := by
  have hBridge1 : q11EdgeS001G027082P01LogDown = N3.frac (1130524182837) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1130524182837 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (31012555061 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P01LogDown - (1 : Rat)) = N3.frac (31012555061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1130524182837 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2230035810613 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P01LogDown + (1 : Rat)) = N3.frac (2230035810613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31012555061 : Int) * 1099511627776 * (2230035810613 : Int) = (31012555061 : Int) * 1099511627776 * (2230035810613 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P01LogDown - (1 : Rat)) / (q11EdgeS001G027082P01LogDown + (1 : Rat))) = N3.frac (31012555061) (2230035810613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P01LogDown = ((q11EdgeS001G027082P01LogDown - (1 : Rat)) / (q11EdgeS001G027082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P01LogDown = N3.frac (31012555061) (2230035810613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt23 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31012555061 : Int) * 2230035810613 = (31012555061 : Int) * 2230035810613 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P01LogDown = q11EdgeS001G027082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P01LogH0 : Rat := ((10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732 : Rat) / 10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785)
def q11EdgeS001G027082P01LogH1 : Rat := ((706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907 : Rat) / 2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265)
def q11EdgeS001G027082P01LogH2 : Rat := ((85244085561753336989340487437796504595031398306774287057572511325419304828512 : Rat) / 426161548462321798066647339147511677961781462512397495278553538574014345475185)
def q11EdgeS001G027082P01LogH3 : Rat := ((2448769319469135633738708671149919913876406107919295 : Rat) / 17138806800907584721731716614515289816741444474603173)
def q11EdgeS001G027082P01LogH4 : Rat := ((54712312889922884048216948 : Rat) / 492332911945021620340141131)
def q11EdgeS001G027082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P01LogP1 : Rat := ((961778571411556713721 : Rat) / 4973059716616380003435769)
def q11EdgeS001G027082P01LogP2 : Rat := ((925018020426454897185457873990829149665841 : Rat) / 24731322945032589786048653123398686604244508621361)
def q11EdgeS001G027082P01LogP3 : Rat := ((889662510215701978230398224483471701561106648621657387249704361 : Rat) / 122990345876571947493981916059887930147700277781355698493089044321504861609)
def q11EdgeS001G027082P01LogP4 : Rat := ((855658338113677329409455410118272002499950477865525879335347469059919544241962237281 : Rat) / 611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321)
def q11EdgeS001G027082P01LogP5 : Rat := ((822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601 : Rat) / 3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849)
def q11EdgeS001G027082P01LogP6 : Rat := ((791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321 : Rat) / 15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881)
theorem q11EdgeS001G027082P01LogH6_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 6 0 = q11EdgeS001G027082P01LogH6 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P01LogH5_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 5 1 = q11EdgeS001G027082P01LogH5 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (961778571411556713721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4973059716616380003435769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH6)) = q11EdgeS001G027082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 5 0 q11EdgeS001G027082P01LogH6 q11EdgeS001G027082P01LogH5 q11EdgeS001G027082P01LogH6_exact hBridge32
theorem q11EdgeS001G027082P01LogH4_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 4 2 = q11EdgeS001G027082P01LogH4 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH4 = N3.frac (54712312889922884048216948) (492332911945021620340141131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54703656882780180037793459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (961778571411556713721 : Int) * (1 : Int) * (54703656882780180037793459 : Int) = (961778571411556713721 : Int) * 4973059716616380003435769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH5) = N3.frac (961778571411556713721) (54703656882780180037793459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54703656882780180037793459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492332911945021620340141131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54703656882780180037793459 + (961778571411556713721 : Int) * 9) * (492332911945021620340141131 : Int) = (54712312889922884048216948 : Int) * 9 * 54703656882780180037793459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH5)) = N3.frac (54712312889922884048216948) (492332911945021620340141131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492332911945021620340141131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492332911945021620340141131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54712312889922884048216948 : Int) * 492332911945021620340141131 = (54712312889922884048216948 : Int) * 492332911945021620340141131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH5)) = q11EdgeS001G027082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 4 1 q11EdgeS001G027082P01LogH5 q11EdgeS001G027082P01LogH4 q11EdgeS001G027082P01LogH5_exact hBridge32
theorem q11EdgeS001G027082P01LogH3_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 3 3 = q11EdgeS001G027082P01LogH3 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH3 = N3.frac (2448769319469135633738708671149919913876406107919295) (17138806800907584721731716614515289816741444474603173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P01LogH4 = N3.frac (54712312889922884048216948) (492332911945021620340141131) := rfl
  have hInt19 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492332911945021620340141131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2448400971558226388818816659216469973820206353514739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (961778571411556713721 : Int) * (54712312889922884048216948 : Int) * (2448400971558226388818816659216469973820206353514739 : Int) = (52621130129892131413144561921420008028536343508 : Int) * 4973059716616380003435769 * 492332911945021620340141131 := rfl
  have hBridge23 : ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH4) = N3.frac (52621130129892131413144561921420008028536343508) (2448400971558226388818816659216469973820206353514739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2448400971558226388818816659216469973820206353514739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17138806800907584721731716614515289816741444474603173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2448400971558226388818816659216469973820206353514739 + (52621130129892131413144561921420008028536343508 : Int) * 7) * (17138806800907584721731716614515289816741444474603173 : Int) = (2448769319469135633738708671149919913876406107919295 : Int) * 7 * 2448400971558226388818816659216469973820206353514739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH4)) = N3.frac (2448769319469135633738708671149919913876406107919295) (17138806800907584721731716614515289816741444474603173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17138806800907584721731716614515289816741444474603173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17138806800907584721731716614515289816741444474603173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2448769319469135633738708671149919913876406107919295 : Int) * 17138806800907584721731716614515289816741444474603173 = (2448769319469135633738708671149919913876406107919295 : Int) * 17138806800907584721731716614515289816741444474603173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH4)) = q11EdgeS001G027082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 3 2 q11EdgeS001G027082P01LogH4 q11EdgeS001G027082P01LogH3 q11EdgeS001G027082P01LogH4_exact hBridge32
theorem q11EdgeS001G027082P01LogH2_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 2 4 = q11EdgeS001G027082P01LogH2 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH2 = N3.frac (85244085561753336989340487437796504595031398306774287057572511325419304828512) (426161548462321798066647339147511677961781462512397495278553538574014345475185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P01LogH3 = N3.frac (2448769319469135633738708671149919913876406107919295) (17138806800907584721731716614515289816741444474603173) := rfl
  have hInt19 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17138806800907584721731716614515289816741444474603173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85232309692464359613329467829502335592356292502479499055710707714802869095037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (961778571411556713721 : Int) * (2448769319469135633738708671149919913876406107919295 : Int) * (85232309692464359613329467829502335592356292502479499055710707714802869095037 : Int) = (2355173857795475202203921658833800535021160858957600372360722123287146695 : Int) * 4973059716616380003435769 * 17138806800907584721731716614515289816741444474603173 := rfl
  have hBridge23 : ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH3) = N3.frac (2355173857795475202203921658833800535021160858957600372360722123287146695) (85232309692464359613329467829502335592356292502479499055710707714802869095037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85232309692464359613329467829502335592356292502479499055710707714802869095037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426161548462321798066647339147511677961781462512397495278553538574014345475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85232309692464359613329467829502335592356292502479499055710707714802869095037 + (2355173857795475202203921658833800535021160858957600372360722123287146695 : Int) * 5) * (426161548462321798066647339147511677961781462512397495278553538574014345475185 : Int) = (85244085561753336989340487437796504595031398306774287057572511325419304828512 : Int) * 5 * 85232309692464359613329467829502335592356292502479499055710707714802869095037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH3)) = N3.frac (85244085561753336989340487437796504595031398306774287057572511325419304828512) (426161548462321798066647339147511677961781462512397495278553538574014345475185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426161548462321798066647339147511677961781462512397495278553538574014345475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426161548462321798066647339147511677961781462512397495278553538574014345475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85244085561753336989340487437796504595031398306774287057572511325419304828512 : Int) * 426161548462321798066647339147511677961781462512397495278553538574014345475185 = (85244085561753336989340487437796504595031398306774287057572511325419304828512 : Int) * 426161548462321798066647339147511677961781462512397495278553538574014345475185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH3)) = q11EdgeS001G027082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 2 3 q11EdgeS001G027082P01LogH3 q11EdgeS001G027082P01LogH2 q11EdgeS001G027082P01LogH3_exact hBridge32
theorem q11EdgeS001G027082P01LogH1_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 1 5 = q11EdgeS001G027082P01LogH1 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH1 = N3.frac (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907) (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P01LogH2 = N3.frac (85244085561753336989340487437796504595031398306774287057572511325419304828512) (426161548462321798066647339147511677961781462512397495278553538574014345475185) := rfl
  have hInt19 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426161548462321798066647339147511677961781462512397495278553538574014345475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (961778571411556713721 : Int) * (85244085561753336989340487437796504595031398306774287057572511325419304828512 : Int) * (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) = (81985934832867632422036283818505816595236044800292991657723314064960340462534294523946746182413152 : Int) * 4973059716616380003435769 * 426161548462321798066647339147511677961781462512397495278553538574014345475185 := rfl
  have hBridge23 : ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH2) = N3.frac (81985934832867632422036283818505816595236044800292991657723314064960340462534294523946746182413152) (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 + (81985934832867632422036283818505816595236044800292991657723314064960340462534294523946746182413152 : Int) * 3) * (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) = (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907 : Int) * 3 * 2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH2)) = N3.frac (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907) (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907 : Int) * 2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 = (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907 : Int) * 2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH2)) = q11EdgeS001G027082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 1 4 q11EdgeS001G027082P01LogH2 q11EdgeS001G027082P01LogH1 q11EdgeS001G027082P01LogH2_exact hBridge32
theorem q11EdgeS001G027082P01LogH0_exact : hsum (q11EdgeS001G027082P01LogY ^ 2) 0 6 = q11EdgeS001G027082P01LogH0 := by
  have hBridge1 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt2 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge6 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge8 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P01LogH0 = N3.frac (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732) (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P01LogH1 = N3.frac (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907) (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265) := rfl
  have hInt19 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (961778571411556713721 : Int) * (706524262411110112465531740478566204495492065595986307155503824396143322324029526322643021425826043907 : Int) * (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) = (679519895769361302092818329878403220284744273750842745107101832873391323742521729790594938253972582852484875285179175347947 : Int) * 4973059716616380003435769 * 2119326829428831734499329112584243096036690488653558042491538303246235085950700976084357224038930892265 := rfl
  have hBridge23 : ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH1) = N3.frac (679519895769361302092818329878403220284744273750842745107101832873391323742521729790594938253972582852484875285179175347947) (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 + (679519895769361302092818329878403220284744273750842745107101832873391323742521729790594938253972582852484875285179175347947 : Int) * 1) * (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) = (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732 : Int) * 1 * 10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH1)) = N3.frac (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732) (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732 : Int) * 10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 = (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732 : Int) * 10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P01LogY ^ 2) * q11EdgeS001G027082P01LogH1)) = q11EdgeS001G027082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 0 5 q11EdgeS001G027082P01LogH1 q11EdgeS001G027082P01LogH0 q11EdgeS001G027082P01LogH1_exact hBridge32
theorem q11EdgeS001G027082P01LogP0_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P01LogP0 := by
  have hBridge1 : q11EdgeS001G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P01LogP1_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P01LogP1 := by
  have hBridge1 : q11EdgeS001G027082P01LogP1 = N3.frac (961778571411556713721) (4973059716616380003435769) := rfl
  have hBridge2 : q11EdgeS001G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt4 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge8 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge10 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (961778571411556713721 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 1 * 4973059716616380003435769 := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogP0 * (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (961778571411556713721 : Int) * 4973059716616380003435769 = (961778571411556713721 : Int) * 4973059716616380003435769 := rfl
  have hBridge19 : (q11EdgeS001G027082P01LogP0 * (q11EdgeS001G027082P01LogY ^ 2)) = q11EdgeS001G027082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 0 q11EdgeS001G027082P01LogP0 q11EdgeS001G027082P01LogP1 q11EdgeS001G027082P01LogP0_exact hBridge19
theorem q11EdgeS001G027082P01LogP2_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P01LogP2 := by
  have hBridge1 : q11EdgeS001G027082P01LogP2 = N3.frac (925018020426454897185457873990829149665841) (24731322945032589786048653123398686604244508621361) := rfl
  have hBridge2 : q11EdgeS001G027082P01LogP1 = N3.frac (961778571411556713721) (4973059716616380003435769) := rfl
  have hBridge3 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt4 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge8 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge10 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge9.trans hBridge8
  have hInt11 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24731322945032589786048653123398686604244508621361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (961778571411556713721 : Int) * (961778571411556713721 : Int) * (24731322945032589786048653123398686604244508621361 : Int) = (925018020426454897185457873990829149665841 : Int) * 4973059716616380003435769 * 4973059716616380003435769 := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogP1 * (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (925018020426454897185457873990829149665841) (24731322945032589786048653123398686604244508621361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24731322945032589786048653123398686604244508621361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24731322945032589786048653123398686604244508621361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (925018020426454897185457873990829149665841 : Int) * 24731322945032589786048653123398686604244508621361 = (925018020426454897185457873990829149665841 : Int) * 24731322945032589786048653123398686604244508621361 := rfl
  have hBridge19 : (q11EdgeS001G027082P01LogP1 * (q11EdgeS001G027082P01LogY ^ 2)) = q11EdgeS001G027082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 1 q11EdgeS001G027082P01LogP1 q11EdgeS001G027082P01LogP2 q11EdgeS001G027082P01LogP1_exact hBridge19
theorem q11EdgeS001G027082P01LogP3_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P01LogP3 := by
  have hBridge1 : q11EdgeS001G027082P01LogP3 = N3.frac (889662510215701978230398224483471701561106648621657387249704361) (122990345876571947493981916059887930147700277781355698493089044321504861609) := rfl
  have hBridge2 : q11EdgeS001G027082P01LogP2 = N3.frac (925018020426454897185457873990829149665841) (24731322945032589786048653123398686604244508621361) := rfl
  have hBridge3 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt4 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge8 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge10 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge9.trans hBridge8
  have hInt11 : (24731322945032589786048653123398686604244508621361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122990345876571947493981916059887930147700277781355698493089044321504861609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (925018020426454897185457873990829149665841 : Int) * (961778571411556713721 : Int) * (122990345876571947493981916059887930147700277781355698493089044321504861609 : Int) = (889662510215701978230398224483471701561106648621657387249704361 : Int) * 24731322945032589786048653123398686604244508621361 * 4973059716616380003435769 := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogP2 * (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (889662510215701978230398224483471701561106648621657387249704361) (122990345876571947493981916059887930147700277781355698493089044321504861609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122990345876571947493981916059887930147700277781355698493089044321504861609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122990345876571947493981916059887930147700277781355698493089044321504861609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889662510215701978230398224483471701561106648621657387249704361 : Int) * 122990345876571947493981916059887930147700277781355698493089044321504861609 = (889662510215701978230398224483471701561106648621657387249704361 : Int) * 122990345876571947493981916059887930147700277781355698493089044321504861609 := rfl
  have hBridge19 : (q11EdgeS001G027082P01LogP2 * (q11EdgeS001G027082P01LogY ^ 2)) = q11EdgeS001G027082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 2 q11EdgeS001G027082P01LogP2 q11EdgeS001G027082P01LogP3 q11EdgeS001G027082P01LogP2_exact hBridge19
theorem q11EdgeS001G027082P01LogP4_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P01LogP4 := by
  have hBridge1 : q11EdgeS001G027082P01LogP4 = N3.frac (855658338113677329409455410118272002499950477865525879335347469059919544241962237281) (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321) := rfl
  have hBridge2 : q11EdgeS001G027082P01LogP3 = N3.frac (889662510215701978230398224483471701561106648621657387249704361) (122990345876571947493981916059887930147700277781355698493089044321504861609) := rfl
  have hBridge3 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt4 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge8 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge10 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge9.trans hBridge8
  have hInt11 : (122990345876571947493981916059887930147700277781355698493089044321504861609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (889662510215701978230398224483471701561106648621657387249704361 : Int) * (961778571411556713721 : Int) * (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 : Int) = (855658338113677329409455410118272002499950477865525879335347469059919544241962237281 : Int) * 122990345876571947493981916059887930147700277781355698493089044321504861609 * 4973059716616380003435769 := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogP3 * (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (855658338113677329409455410118272002499950477865525879335347469059919544241962237281) (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (855658338113677329409455410118272002499950477865525879335347469059919544241962237281 : Int) * 611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 = (855658338113677329409455410118272002499950477865525879335347469059919544241962237281 : Int) * 611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 := rfl
  have hBridge19 : (q11EdgeS001G027082P01LogP3 * (q11EdgeS001G027082P01LogY ^ 2)) = q11EdgeS001G027082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 3 q11EdgeS001G027082P01LogP3 q11EdgeS001G027082P01LogP4 q11EdgeS001G027082P01LogP3_exact hBridge19
theorem q11EdgeS001G027082P01LogP5_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P01LogP5 := by
  have hBridge1 : q11EdgeS001G027082P01LogP5 = N3.frac (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601) (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849) := rfl
  have hBridge2 : q11EdgeS001G027082P01LogP4 = N3.frac (855658338113677329409455410118272002499950477865525879335347469059919544241962237281) (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321) := rfl
  have hBridge3 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt4 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge8 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge10 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge9.trans hBridge8
  have hInt11 : (611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (855658338113677329409455410118272002499950477865525879335347469059919544241962237281 : Int) * (961778571411556713721 : Int) * (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 : Int) = (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601 : Int) * 611638334611495450071956453848266405782594657620074471137529091845955291760664062362007856865492321 * 4973059716616380003435769 := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogP4 * (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601) (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601 : Int) * 3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 = (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601 : Int) * 3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 := rfl
  have hBridge19 : (q11EdgeS001G027082P01LogP4 * (q11EdgeS001G027082P01LogY ^ 2)) = q11EdgeS001G027082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 4 q11EdgeS001G027082P01LogP4 q11EdgeS001G027082P01LogP5 q11EdgeS001G027082P01LogP4_exact hBridge19
theorem q11EdgeS001G027082P01LogP6_exact : (q11EdgeS001G027082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P01LogP6 := by
  have hBridge1 : q11EdgeS001G027082P01LogP6 = N3.frac (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321) (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881) := rfl
  have hBridge2 : q11EdgeS001G027082P01LogP5 = N3.frac (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601) (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849) := rfl
  have hBridge3 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hInt4 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge8 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge10 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge9.trans hBridge8
  have hInt11 : (3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (822953854047359351136559622046105641766271115456354125526248300037650520715960931672965151894949190432601 : Int) * (961778571411556713721 : Int) * (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 : Int) = (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321 : Int) * 3041713962994758172059417536724182469054801146445284901127171589173600166249712275039337163429213299764646365192875686229849 * 4973059716616380003435769 := rfl
  have hBridge15 : (q11EdgeS001G027082P01LogP5 * (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321) (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321 : Int) * 15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 = (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321 : Int) * 15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 := rfl
  have hBridge19 : (q11EdgeS001G027082P01LogP5 * (q11EdgeS001G027082P01LogY ^ 2)) = q11EdgeS001G027082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01LogY ^ 2) 5 q11EdgeS001G027082P01LogP5 q11EdgeS001G027082P01LogP6 q11EdgeS001G027082P01LogP5_exact hBridge19
def q11EdgeS001G027082P01LogPositive : QI := ⟨((1554830012397 : Rat) / 1099511627776), ((1554830012399 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P01LogPositive_exact : logPos q11EdgeS001G027082P01LogArgument q11EdgeS001G027082P01LogK = q11EdgeS001G027082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P01LogArgument q11EdgeS001G027082P01LogK q11EdgeS001G027082P01LogDown q11EdgeS001G027082P01LogUp q11EdgeS001G027082P01LogY q11EdgeS001G027082P01LogH0 q11EdgeS001G027082P01LogP6 q11EdgeS001G027082P01LogPositive
    q11EdgeS001G027082P01LogDown_exact q11EdgeS001G027082P01LogUp_exact q11EdgeS001G027082P01LogY_exact q11EdgeS001G027082P01LogH0_exact q11EdgeS001G027082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01LogDown = N3.frac (1130524182837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P01LogUp = N3.frac (565262091419) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082P01LogY = N3.frac (31012555061) (2230035810613) := rfl
  have hBridge7 : q11EdgeS001G027082P01LogH0 = N3.frac (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732) (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785) := rfl
  have hBridge8 : q11EdgeS001G027082P01LogP6 = N3.frac (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321) (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1130524182837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130524182836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2230035810613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2230035810612 rfl
  have hInt15 : (0 : Int) * 2230035810613 ≤ (31012555061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31012555061 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G027082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31012555061 : Int) * (10540218401672606427487974583079170658495170716706663025150756658319397967378995554741093866220478056267352140268599431961774732 : Int) * (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) = (326879103536837121327853315673111298968797109254460219653060668691942693187712581496282413125531943685733514386756135213067862123428518652 : Int) * 2230035810613 * 10539538881776837066185881764749292255274885972432912182405649556486524576055253033011303271282224083684499655393314252786426785 := rfl
  have hBridge21 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0) = N3.frac (326879103536837121327853315673111298968797109254460219653060668691942693187712581496282413125531943685733514386756135213067862123428518652) (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (326879103536837121327853315673111298968797109254460219653060668691942693187712581496282413125531943685733514386756135213067862123428518652 : Int) * (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) = (653758207073674242655706631346222597937594218508920439306121337383885386375425162992564826251063887371467028773512270426135724246857037304 : Int) * 1 * 23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) = N3.frac (653758207073674242655706631346222597937594218508920439306121337383885386375425162992564826251063887371467028773512270426135724246857037304) (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33732915842530795544123191965024497514341788271419317999991871335548801610350333722461512072531276275791755485551082176905241646270508923209754645419351016834053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31012555061 : Int) * (791499382083304026775370228799524964600279209293512505976131786110994234101361050631998376234273135105512746225881681902418321 : Int) * (33732915842530795544123191965024497514341788271419317999991871335548801610350333722461512072531276275791755485551082176905241646270508923209754645419351016834053 : Int) = (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * 2230035810613 * 15126625178838798247591821693325503511234312698786968948106469810616868801062971785825228684475883412925122020093472121682181971633599630222242068881 := rfl
  have hBridge31 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) = N3.frac (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581) (33732915842530795544123191965024497514341788271419317999991871335548801610350333722461512072531276275791755485551082176905241646270508923209754645419351016834053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2230035810613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31012555061 : Int) * (31012555061 : Int) * (4973059716616380003435769 : Int) = (961778571411556713721 : Int) * 2230035810613 * 2230035810613 := rfl
  have hBridge36 : (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) = N3.frac (961778571411556713721) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G027082P01LogY ^ 2) = (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogY) := pow_two q11EdgeS001G027082P01LogY
  have hBridge38 : (q11EdgeS001G027082P01LogY ^ 2) = N3.frac (961778571411556713721) (4973059716616380003435769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4973059716616380003435769 - (961778571411556713721 : Int) * 1) * (4973059716616380003435769 : Int) = (4972097938044968446722048 : Int) * 1 * 4973059716616380003435769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2)) = N3.frac (4972097938044968446722048) (4973059716616380003435769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33732915842530795544123191965024497514341788271419317999991871335548801610350333722461512072531276275791755485551082176905241646270508923209754645419351016834053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4973059716616380003435769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33726391972427210736400879690118334549036888811671743652321734593640671856678273512341485395616128690851719721818236108119549012373811905751585558263173507710976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4972097938044968446722048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * 4973059716616380003435769 * (33726391972427210736400879690118334549036888811671743652321734593640671856678273512341485395616128690851719721818236108119549012373811905751585558263173507710976 : Int) = (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * 33732915842530795544123191965024497514341788271419317999991871335548801610350333722461512072531276275791755485551082176905241646270508923209754645419351016834053 * (4972097938044968446722048 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))) = N3.frac (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581) (33726391972427210736400879690118334549036888811671743652321734593640671856678273512341485395616128690851719721818236108119549012373811905751585558263173507710976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33726391972427210736400879690118334549036888811671743652321734593640671856678273512341485395616128690851719721818236108119549012373811905751585558263173507710976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * (16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 : Int) = (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * 1 * 33726391972427210736400879690118334549036888811671743652321734593640671856678273512341485395616128690851719721818236108119549012373811905751585558263173507710976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2)))) = N3.frac (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581) (16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G027082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G027082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G027082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G027082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565262091419 : Int) * 1099511627776 - (1130524182837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G027082P01LogUp - q11EdgeS001G027082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130524182837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1130524182837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1130524182837 : Int) = (1 : Int) * 1099511627776 * (1130524182837 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G027082P01LogUp - q11EdgeS001G027082P01LogDown) / q11EdgeS001G027082P01LogDown) = N3.frac (1) (1130524182837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((653758207073674242655706631346222597937594218508920439306121337383885386375425162992564826251063887371467028773512270426135724246857037304 : Int) * 16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 - (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * 23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205) * (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) = (25798014550563422278538687484723527094555512455231494568173334698698257914450313148436011764623672105078869319945742123886184192417490973771372591899481751462637 : Int) * 23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 * 16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) = N3.frac (25798014550563422278538687484723527094555512455231494568173334698698257914450313148436011764623672105078869319945742123886184192417490973771372591899481751462637) (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G027082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((25798014550563422278538687484723527094555512455231494568173334698698257914450313148436011764623672105078869319945742123886184192417490973771372591899481751462637 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840) * (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 : Int) = (125079389323108252038310640145427838564331448900759373478796789614544915363046709538390938414724240550783446601536761412986607343962149344281885381974847365941546651712349228381 : Int) * 927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogK : Rat) * L2.lo)) = N3.frac (125079389323108252038310640145427838564331448900759373478796789614544915363046709538390938414724240550783446601536761412986607343962149344281885381974847365941546651712349228381) (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((653758207073674242655706631346222597937594218508920439306121337383885386375425162992564826251063887371467028773512270426135724246857037304 : Int) * 16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 + (24546418167605943019174187499305435895310234834188599501676878568559483742521983437765658491427989437772806086967475603270035409067672581 : Int) * 23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205) * (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) = (25798014550563422278541387590721963748287621615856418166121818824530018660395497605078553307835349523257023542379799202724339201087057396087732295794479195446547 : Int) * 23503549133710440420659057573388862923209973264675572090451225625090230765174522367348188538965433228356874336758348707053225649451250469205 * 16863195986213605368200439845059167274518444405835871826160867296820335928339136756170742697808064345425859860909118054059774506186905952875792779131586753855488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) = N3.frac (25798014550563422278541387590721963748287621615856418166121818824530018660395497605078553307835349523257023542379799202724339201087057396087732295794479195446547) (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130524182837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((25798014550563422278541387590721963748287621615856418166121818824530018660395497605078553307835349523257023542379799202724339201087057396087732295794479195446547 : Int) * 1130524182837 + (1 : Int) * 927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840) * (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) = (25798014551383816740970567305692271893406189528660492178670418162616242857010646898268791818973328183988541977043535889195724990866419843900417348637471998958867 : Int) * 927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 * 1130524182837 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogUp - q11EdgeS001G027082P01LogDown) / q11EdgeS001G027082P01LogDown)) = N3.frac (25798014551383816740970567305692271893406189528660492178670418162616242857010646898268791818973328183988541977043535889195724990866419843900417348637471998958867) (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G027082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((25798014551383816740970567305692271893406189528660492178670418162616242857010646898268791818973328183988541977043535889195724990866419843900417348637471998958867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840) * (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 : Int) = (125079389323186490951301861704900136365287481220437251478168710424153368240419263282943838443569737789141796816862754077639087029092166801869663468867790738888530676304221876899 : Int) * 927475779241748295251024191478254200098514442320972950438847701325118476058652521589390848379443538998422292350001492973287597840279827408168602852237271462051840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogUp - q11EdgeS001G027082P01LogDown) / q11EdgeS001G027082P01LogDown)) + ((q11EdgeS001G027082P01LogK : Rat) * L2.hi)) = N3.frac (125079389323186490951301861704900136365287481220437251478168710424153368240419263282943838443569737789141796816862754077639087029092166801869663468867790738888530676304221876899) (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554830012397 : Int) * 88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 ≤ (125079389323108252038310640145427838564331448900759373478796789614544915363046709538390938414724240550783446601536761412986607343962149344281885381974847365941546651712349228381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63975666966192759948732864786382658599065248492176902639622350916348555849910730599679502255277927863657686507433579614479912534452788733364025391631797443287637818170887110656 rfl
  have hInt114 : (125079389323108252038310640145427838564331448900759373478796789614544915363046709538390938414724240550783446601536761412986607343962149344281885381974847365941546651712349228381 : Int) * 1099511627776 < ((1554830012397 : Int)+1) * 88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24475316008980073994731814118937909495046617726482779676094173334170097643841989431047011452783627903251177737981296653266783731748214094105667110603354940712362181829112889343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogK : Rat) * L2.lo))) = N3.frac (1554830012397) 1099511627776 := root129_rdn_cert (1554830012397 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554830012399 : Int)-1) * 88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 < (125079389323186490951301861704900136365287481220437251478168710424153368240419263282943838443569737789141796816862754077639087029092166801869663468867790738888530676304221876899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61549278569422776059319532589254435320442217340476175324263631074717388015561214626263011102718683351711119457102339298810653259886712628617671126126892088165147650289381146623 rfl
  have hInt118 : (125079389323186490951301861704900136365287481220437251478168710424153368240419263282943838443569737789141796816862754077639087029092166801869663468867790738888530676304221876899 : Int) * 1099511627776 ≤ (1554830012399 : Int) * 88450982975172833943464678905320568094111866218659682315716524250518653493752720030726513708061555766908864245414876267746696266201002827469692502235152384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26901704405750057884145146316066132773669648878183506991452893175801265478191505404463502605342872415197744788312536968936043006314290198852021376108260295834852349710618853376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogUp - q11EdgeS001G027082P01LogDown) / q11EdgeS001G027082P01LogDown)) + ((q11EdgeS001G027082P01LogK : Rat) * L2.hi))) = N3.frac (1554830012399) 1099511627776 := root129_rup_cert (1554830012399 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G027082P01LogPositive.lo = N3.frac (1554830012397) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G027082P01LogPositive.hi = N3.frac (1554830012399) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554830012397 : Int) * 1099511627776 = (1554830012397 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogK : Rat) * L2.lo))) = q11EdgeS001G027082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554830012399 : Int) * 1099511627776 = (1554830012399 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P01LogY * q11EdgeS001G027082P01LogP6) / ((1 : Rat) - (q11EdgeS001G027082P01LogY ^ 2))))) + ((q11EdgeS001G027082P01LogUp - q11EdgeS001G027082P01LogDown) / q11EdgeS001G027082P01LogDown)) + ((q11EdgeS001G027082P01LogK : Rat) * L2.hi))) = q11EdgeS001G027082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G027082P01LogValue : QI := ⟨((1554830012397 : Rat) / 1099511627776), ((1554830012399 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P01LogValue_exact : logI q11EdgeS001G027082P01LogArgument = q11EdgeS001G027082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P01LogArgument q11EdgeS001G027082P01LogK q11EdgeS001G027082P01LogPositive q11EdgeS001G027082P01LogValue q11EdgeS001G027082P01LogK_exact q11EdgeS001G027082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01LogArgument = N3.frac (100950672078056424983740874306838611865329) (24545347960420638285383355598471506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24545347960420638285383355598471506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24545347960420638285383355598471506249999 rfl
  have hInt7 : (0 : Int) * 24545347960420638285383355598471506250000 < (100950672078056424983740874306838611865329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100950672078056424983740874306838611865328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P01LogPositive.lo = N3.frac (1554830012397) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082P01LogPositive.hi = N3.frac (1554830012399) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082P01LogValue.lo = N3.frac (1554830012397) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082P01LogValue.hi = N3.frac (1554830012399) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1554830012397 : Int) * 1099511627776 = (1554830012397 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082P01LogPositive.lo = q11EdgeS001G027082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1554830012399 : Int) * 1099511627776 = (1554830012399 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082P01LogPositive.hi = q11EdgeS001G027082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P01AtanMagnitude : Rat := ((317185902234037589927 : Rat) / 18541183943750000000)
def q11EdgeS001G027082P01AtanReduced : Rat := ((18541183943750000000 : Rat) / 317185902234037589927)
def q11EdgeS001G027082P01AtanRatio : Rat := ((18541183943750000000 : Rat) / 317185902234037589927)
def q11EdgeS001G027082P01AtanDown : Rat := ((32136118275 : Rat) / 549755813888)
def q11EdgeS001G027082P01AtanUp : Rat := ((64272236551 : Rat) / 1099511627776)
def q11EdgeS001G027082P01AtanIndex : Nat := 0
theorem q11EdgeS001G027082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P01AtanArgument = q11EdgeS001G027082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P01AtanArgument = N3.frac (317185902234037589927) (18541183943750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18541183943750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18541183943749999999 rfl
  have hInt5 : (0 : Int) * 18541183943750000000 ≤ (317185902234037589927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317185902234037589927 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P01AtanMagnitude = N3.frac (317185902234037589927) (18541183943750000000) := rfl
  have hInt8 : (18541183943750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18541183943750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317185902234037589927 : Int) * 18541183943750000000 = (317185902234037589927 : Int) * 18541183943750000000 := rfl
  have hBridge11 : q11EdgeS001G027082P01AtanArgument = q11EdgeS001G027082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P01AtanMagnitude = q11EdgeS001G027082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P01AtanMagnitude = N3.frac (317185902234037589927) (18541183943750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18541183943750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18541183943749999999 rfl
  have hInt5 : (1 : Int) * 18541183943750000000 < (317185902234037589927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298644718290287589926 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18541183943750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18541183943750000000 * (317185902234037589927 : Int) = (18541183943750000000 : Int) * 1 * (317185902234037589927 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P01AtanMagnitude) = N3.frac (18541183943750000000) (317185902234037589927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P01AtanReduced = N3.frac (18541183943750000000) (317185902234037589927) := rfl
  have hInt14 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18541183943750000000 : Int) * 317185902234037589927 = (18541183943750000000 : Int) * 317185902234037589927 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P01AtanMagnitude) = q11EdgeS001G027082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P01AtanIndex_exact : atIdx q11EdgeS001G027082P01AtanReduced = q11EdgeS001G027082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P01AtanReduced = N3.frac (18541183943750000000) (317185902234037589927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317185902234037589927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317185902234037589926 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18541183943750000000 : Int) * 8 < (1 : Int) * 317185902234037589927 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168856430684037589926 rfl
  have hBridge13 : q11EdgeS001G027082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P01AtanIndex]
theorem q11EdgeS001G027082P01AtanRatio_exact : (q11EdgeS001G027082P01AtanReduced - (q11EdgeS001G027082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P01AtanReduced * ((q11EdgeS001G027082P01AtanIndex : Rat) / 4)) = q11EdgeS001G027082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P01AtanReduced = N3.frac (18541183943750000000) (317185902234037589927) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18541183943750000000 : Int) * 1 - (0 : Int) * 317185902234037589927) * (317185902234037589927 : Int) = (18541183943750000000 : Int) * 317185902234037589927 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P01AtanReduced - ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (18541183943750000000) (317185902234037589927) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18541183943750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317185902234037589927 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P01AtanReduced * ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P01AtanReduced * ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18541183943750000000 : Int) * 1 * (317185902234037589927 : Int) = (18541183943750000000 : Int) * 317185902234037589927 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P01AtanReduced - ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P01AtanReduced * ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18541183943750000000) (317185902234037589927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P01AtanRatio = N3.frac (18541183943750000000) (317185902234037589927) := rfl
  have hInt35 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317185902234037589927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18541183943750000000 : Int) * 317185902234037589927 = (18541183943750000000 : Int) * 317185902234037589927 := rfl
  have hBridge38 : ((q11EdgeS001G027082P01AtanReduced - ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P01AtanReduced * ((q11EdgeS001G027082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P01AtanDown_exact : rdn q11EdgeS001G027082P01AtanRatio = q11EdgeS001G027082P01AtanDown := by
  have hBridge1 : q11EdgeS001G027082P01AtanRatio = N3.frac (18541183943750000000) (317185902234037589927) := rfl
  have hInt2 : 0 < (317185902234037589927 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64272236550 : Int) * 317185902234037589927 ≤ (18541183943750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175560280219958768150 rfl
  have hInt4 : (18541183943750000000 : Int) * 1099511627776 < ((64272236550 : Int)+1) * 317185902234037589927 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141625622014078821776 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P01AtanRatio) = N3.frac (64272236550) 1099511627776 := root129_rdn_cert (64272236550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64272236550 : Int) * 549755813888 = (32136118275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P01AtanRatio) = q11EdgeS001G027082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P01AtanUp_exact : rup q11EdgeS001G027082P01AtanRatio = q11EdgeS001G027082P01AtanUp := by
  have hBridge1 : q11EdgeS001G027082P01AtanRatio = N3.frac (18541183943750000000) (317185902234037589927) := rfl
  have hInt2 : 0 < (317185902234037589927 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64272236551 : Int)-1) * 317185902234037589927 < (18541183943750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175560280219958768149 rfl
  have hInt4 : (18541183943750000000 : Int) * 1099511627776 ≤ (64272236551 : Int) * 317185902234037589927 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141625622014078821777 rfl
  have hBridge5 : (rup q11EdgeS001G027082P01AtanRatio) = N3.frac (64272236551) 1099511627776 := root129_rup_cert (64272236551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P01AtanUp = N3.frac (64272236551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64272236551 : Int) * 1099511627776 = (64272236551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P01AtanRatio) = q11EdgeS001G027082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P01AtanH0 : Rat := ((193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G027082P01AtanH1 : Rat := ((641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G027082P01AtanH2 : Rat := ((2120563280216984008362546451103720087212031135270604953212568752645086293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G027082P01AtanH3 : Rat := ((1002119451269827121011789553520744531304643887671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G027082P01AtanH4 : Rat := ((3315251433060167129661359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G027082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P01AtanP1 : Rat := ((1032730097784788975625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G027082P01AtanP2 : Rat := ((1066531454870579799459367507512536844140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G027082P01AtanP3 : Rat := ((1101439133679047126681636391359605358796594819648816377197265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G027082P01AtanP4 : Rat := ((1137489344228355595438764470642116233145553461899859874408496943945381323394775390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G027082P01AtanP5 : Rat := ((1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G027082P01AtanP6 : Rat := ((1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G027082P01AtanH6_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 6 0 = q11EdgeS001G027082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P01AtanH5_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 5 1 = q11EdgeS001G027082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1032730097784788975625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH6)) = q11EdgeS001G027082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P01AtanDown ^ 2) 5 0 q11EdgeS001G027082P01AtanH6 q11EdgeS001G027082P01AtanH5 q11EdgeS001G027082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4469dc2faaff764 : q11EdgeS001G027082P01AtanH4 = N3.frac (3315251433060167129661359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanH4_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 4 2 = q11EdgeS001G027082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH4 = N3.frac (3315251433060167129661359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4469dc2faaff764
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1032730097784788975625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1032730097784788975625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH5) = N3.frac (-1032730097784788975625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1032730097784788975625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315251433060167129661359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH5)) = N3.frac (3315251433060167129661359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315251433060167129661359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315251433060167129661359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH5)) = q11EdgeS001G027082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P01AtanDown ^ 2) 4 1 q11EdgeS001G027082P01AtanH5 q11EdgeS001G027082P01AtanH4 q11EdgeS001G027082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bb147604927aab6 : q11EdgeS001G027082P01AtanH3 = N3.frac (1002119451269827121011789553520744531304643887671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanH3_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 3 3 = q11EdgeS001G027082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH3 = N3.frac (1002119451269827121011789553520744531304643887671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1bb147604927aab6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P01AtanH4 = N3.frac (3315251433060167129661359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4469dc2faaff764
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1032730097784788975625 : Int) * (3315251433060167129661359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-380417770738376464749109853100006386972819375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH4) = N3.frac (-380417770738376464749109853100006386972819375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-380417770738376464749109853100006386972819375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002119451269827121011789553520744531304643887671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH4)) = N3.frac (1002119451269827121011789553520744531304643887671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002119451269827121011789553520744531304643887671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002119451269827121011789553520744531304643887671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH4)) = q11EdgeS001G027082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P01AtanDown ^ 2) 3 2 q11EdgeS001G027082P01AtanH4 q11EdgeS001G027082P01AtanH3 q11EdgeS001G027082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_485de9820906e871 : q11EdgeS001G027082P01AtanH2 = N3.frac (2120563280216984008362546451103720087212031135270604953212568752645086293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanH2_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 2 4 = q11EdgeS001G027082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH2 = N3.frac (2120563280216984008362546451103720087212031135270604953212568752645086293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_485de9820906e871
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P01AtanH3 = N3.frac (1002119451269827121011789553520744531304643887671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1bb147604927aab6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1032730097784788975625 : Int) * (1002119451269827121011789553520744531304643887671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1034918918901927633471670895520750428582085631574821155497741657019375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH3) = N3.frac (-1034918918901927633471670895520750428582085631574821155497741657019375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1034918918901927633471670895520750428582085631574821155497741657019375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120563280216984008362546451103720087212031135270604953212568752645086293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH3)) = N3.frac (2120563280216984008362546451103720087212031135270604953212568752645086293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120563280216984008362546451103720087212031135270604953212568752645086293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120563280216984008362546451103720087212031135270604953212568752645086293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH3)) = q11EdgeS001G027082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P01AtanDown ^ 2) 2 3 q11EdgeS001G027082P01AtanH3 q11EdgeS001G027082P01AtanH2 q11EdgeS001G027082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4be701675e0517f0 : q11EdgeS001G027082P01AtanH1 = N3.frac (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanH1_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 1 5 = q11EdgeS001G027082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH1 = N3.frac (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4be701675e0517f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P01AtanH2 = N3.frac (2120563280216984008362546451103720087212031135270604953212568752645086293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_485de9820906e871
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1032730097784788975625 : Int) * (2120563280216984008362546451103720087212031135270604953212568752645086293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-437993904747463752086635623053039973141099402352979510280904091588814371641296340414639721625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH2) = N3.frac (-437993904747463752086635623053039973141099402352979510280904091588814371641296340414639721625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-437993904747463752086635623053039973141099402352979510280904091588814371641296340414639721625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH2)) = N3.frac (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH2)) = q11EdgeS001G027082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P01AtanDown ^ 2) 1 4 q11EdgeS001G027082P01AtanH2 q11EdgeS001G027082P01AtanH1 q11EdgeS001G027082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c989dae2272870e : q11EdgeS001G027082P01AtanH0 = N3.frac (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanH0_exact : hsum (-q11EdgeS001G027082P01AtanDown ^ 2) 0 6 = q11EdgeS001G027082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge8 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (-1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P01AtanH0 = N3.frac (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c989dae2272870e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P01AtanH1 = N3.frac (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4be701675e0517f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1032730097784788975625 : Int) * (641150868933843844464117715689651477050921421408028027429790896328010583780034401415350146046517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-220711933189616991242650382711432986985495975519383826538487291284152771047130518025300977276532119729563073343049375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH1) = N3.frac (-220711933189616991242650382711432986985495975519383826538487291284152771047130518025300977276532119729563073343049375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-220711933189616991242650382711432986985495975519383826538487291284152771047130518025300977276532119729563073343049375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH1)) = N3.frac (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P01AtanDown ^ 2)) * q11EdgeS001G027082P01AtanH1)) = q11EdgeS001G027082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P01AtanDown ^ 2) 0 5 q11EdgeS001G027082P01AtanH1 q11EdgeS001G027082P01AtanH0 q11EdgeS001G027082P01AtanH1_exact hBridge33
theorem q11EdgeS001G027082P01AtanP0_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d530cf37c35974d3 : q11EdgeS001G027082P01AtanP1 = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanP1_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP1 = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d530cf37c35974d3
  have hBridge2 : q11EdgeS001G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge10 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1032730097784788975625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01AtanP0 * (q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1032730097784788975625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1032730097784788975625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P01AtanP0 * (q11EdgeS001G027082P01AtanDown ^ 2)) = q11EdgeS001G027082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01AtanDown ^ 2) 0 q11EdgeS001G027082P01AtanP0 q11EdgeS001G027082P01AtanP1 q11EdgeS001G027082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dff6bf1d95855e01 : q11EdgeS001G027082P01AtanP2 = N3.frac (1066531454870579799459367507512536844140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanP2_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP2 = N3.frac (1066531454870579799459367507512536844140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dff6bf1d95855e01
  have hBridge2 : q11EdgeS001G027082P01AtanP1 = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d530cf37c35974d3
  have hBridge3 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge10 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1032730097784788975625 : Int) * (1032730097784788975625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1066531454870579799459367507512536844140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01AtanP1 * (q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (1066531454870579799459367507512536844140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1066531454870579799459367507512536844140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1066531454870579799459367507512536844140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P01AtanP1 * (q11EdgeS001G027082P01AtanDown ^ 2)) = q11EdgeS001G027082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01AtanDown ^ 2) 1 q11EdgeS001G027082P01AtanP1 q11EdgeS001G027082P01AtanP2 q11EdgeS001G027082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb788bcea20e69c2 : q11EdgeS001G027082P01AtanP3 = N3.frac (1101439133679047126681636391359605358796594819648816377197265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanP3_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP3 = N3.frac (1101439133679047126681636391359605358796594819648816377197265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb788bcea20e69c2
  have hBridge2 : q11EdgeS001G027082P01AtanP2 = N3.frac (1066531454870579799459367507512536844140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dff6bf1d95855e01
  have hBridge3 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge10 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1066531454870579799459367507512536844140625 : Int) * (1032730097784788975625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1101439133679047126681636391359605358796594819648816377197265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01AtanP2 * (q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (1101439133679047126681636391359605358796594819648816377197265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1101439133679047126681636391359605358796594819648816377197265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1101439133679047126681636391359605358796594819648816377197265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P01AtanP2 * (q11EdgeS001G027082P01AtanDown ^ 2)) = q11EdgeS001G027082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01AtanDown ^ 2) 2 q11EdgeS001G027082P01AtanP2 q11EdgeS001G027082P01AtanP3 q11EdgeS001G027082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3320a8f0840309e2 : q11EdgeS001G027082P01AtanP4 = N3.frac (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanP4_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP4 = N3.frac (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3320a8f0840309e2
  have hBridge2 : q11EdgeS001G027082P01AtanP3 = N3.frac (1101439133679047126681636391359605358796594819648816377197265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb788bcea20e69c2
  have hBridge3 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge10 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1101439133679047126681636391359605358796594819648816377197265625 : Int) * (1032730097784788975625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01AtanP3 * (q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P01AtanP3 * (q11EdgeS001G027082P01AtanDown ^ 2)) = q11EdgeS001G027082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01AtanDown ^ 2) 3 q11EdgeS001G027082P01AtanP3 q11EdgeS001G027082P01AtanP4 q11EdgeS001G027082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_225b7d6ce1abb324 : q11EdgeS001G027082P01AtanP5 = N3.frac (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanP5_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP5 = N3.frac (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_225b7d6ce1abb324
  have hBridge2 : q11EdgeS001G027082P01AtanP4 = N3.frac (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3320a8f0840309e2
  have hBridge3 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge10 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1137489344228355595438764470642116233145553461899859874408496943945381323394775390625 : Int) * (1032730097784788975625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01AtanP4 * (q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P01AtanP4 * (q11EdgeS001G027082P01AtanDown ^ 2)) = q11EdgeS001G027082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01AtanDown ^ 2) 4 q11EdgeS001G027082P01AtanP4 q11EdgeS001G027082P01AtanP5 q11EdgeS001G027082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15462fdd06d42592 : q11EdgeS001G027082P01AtanP6 = N3.frac (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanP6_exact : (q11EdgeS001G027082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P01AtanP6 = N3.frac (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15462fdd06d42592
  have hBridge2 : q11EdgeS001G027082P01AtanP5 = N3.frac (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_225b7d6ce1abb324
  have hBridge3 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32136118275 : Int) * (32136118275 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1032730097784788975625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P01AtanDown ^ 2) = (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanDown) := pow_two q11EdgeS001G027082P01AtanDown
  have hBridge10 : (q11EdgeS001G027082P01AtanDown ^ 2) = N3.frac (1032730097784788975625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1174719481694105161469292183149011241072553826419010665272358363713002686246313613190361766910552978515625 : Int) * (1032730097784788975625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P01AtanP5 * (q11EdgeS001G027082P01AtanDown ^ 2)) = N3.frac (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P01AtanP5 * (q11EdgeS001G027082P01AtanDown ^ 2)) = q11EdgeS001G027082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P01AtanDown ^ 2) 5 q11EdgeS001G027082P01AtanP5 q11EdgeS001G027082P01AtanP6 q11EdgeS001G027082P01AtanP5_exact hBridge19
def q11EdgeS001G027082P01AtanSeries : QI := ⟨((24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Rat) / (1001 * 2 ^ 507)), ((24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G027082P01AtanShifted : QI := ⟨((24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Rat) / (1001 * 2 ^ 507)), ((24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G027082P01AtanPositive : QI := ⟨((60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G027082P01AtanValue : QI := ⟨((1662909646351 : Rat) / 1099511627776), ((1662909646353 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_98b4d54805fffee1 : q11EdgeS001G027082P01AtanSeries.lo = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d37588843569b3d6 : q11EdgeS001G027082P01AtanSeries.hi = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanSeries_exact : atser q11EdgeS001G027082P01AtanRatio = q11EdgeS001G027082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P01AtanRatio q11EdgeS001G027082P01AtanDown q11EdgeS001G027082P01AtanUp q11EdgeS001G027082P01AtanH0 q11EdgeS001G027082P01AtanP6 q11EdgeS001G027082P01AtanSeries
    q11EdgeS001G027082P01AtanDown_exact q11EdgeS001G027082P01AtanUp_exact q11EdgeS001G027082P01AtanH0_exact q11EdgeS001G027082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01AtanDown = N3.frac (32136118275) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082P01AtanUp = N3.frac (64272236551) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P01AtanH0 = N3.frac (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c989dae2272870e
  have hBridge7 : q11EdgeS001G027082P01AtanP6 = N3.frac (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15462fdd06d42592
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32136118275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32136118275 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (32136118275 : Int) * (193952374602642376566868459230796295844447459149334337353110702604838764118891123375024203126796332158165499662888939873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (6232876449947621540879973252207885285689054549246239152698315978077449111029511302627394972670351752070992504191071599948091479075 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanH0) = N3.frac (6232876449947621540879973252207885285689054549246239152698315978077449111029511302627394972670351752070992504191071599948091479075) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32136118275 : Int) * (1213168165199649846417830508095331176754281315808365490728806626401134426214644573274620523934783267002978215277194976806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) = N3.frac (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) / (13 : Rat)) = N3.frac (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((6232876449947621540879973252207885285689054549246239152698315978077449111029511302627394972670351752070992504191071599948091479075 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanH0) - ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) / (13 : Rat))) = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((6232876449947621540879973252207885285689054549246239152698315978077449111029511302627394972670351752070992504191071599948091479075 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (38986515644320686453068986277054907671470514977440260644489345695630593515008078543840109212910663454898612703396349684894084930419921875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24489027130131360909345203332994368080202950549186406537693570054777083316872733266466338149141734524854651429382497569186874424653250665657848835060102775 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanH0) + ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) / (13 : Rat))) = N3.frac (24489027130131360909345203332994368080202950549186406537693570054777083316872733266466338149141734524854651429382497569186874424653250665657848835060102775) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64272236551 : Int) * 549755813888 - (32136118275 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G027082P01AtanUp - q11EdgeS001G027082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((24489027130131360909345203332994368080202950549186406537693570054777083316872733266466338149141734524854651429382497569186874424653250665657848835060102775 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanH0) + ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P01AtanUp - q11EdgeS001G027082P01AtanDown)) = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P01AtanSeries.lo = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98b4d54805fffee1
  have hBridge52 : q11EdgeS001G027082P01AtanSeries.hi = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d37588843569b3d6
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanH0) - ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) / (13 : Rat))) = q11EdgeS001G027082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanH0) + ((q11EdgeS001G027082P01AtanDown * q11EdgeS001G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P01AtanUp - q11EdgeS001G027082P01AtanDown)) = q11EdgeS001G027082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1546b1391243b88 : q11EdgeS001G027082P01AtanShifted.lo = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90029246cfccc78c : q11EdgeS001G027082P01AtanShifted.hi = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanShifted_exact : atanS q11EdgeS001G027082P01AtanReduced = q11EdgeS001G027082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P01AtanReduced q11EdgeS001G027082P01AtanRatio q11EdgeS001G027082P01AtanIndex q11EdgeS001G027082P01AtanSeries q11EdgeS001G027082P01AtanShifted
    q11EdgeS001G027082P01AtanIndex_exact q11EdgeS001G027082P01AtanRatio_exact q11EdgeS001G027082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01AtanSeries.lo = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98b4d54805fffee1
  have hBridge5 : q11EdgeS001G027082P01AtanSeries.hi = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d37588843569b3d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P01AtanSeries.lo) = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P01AtanSeries.hi) = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P01AtanShifted.lo = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1546b1391243b88
  have hBridge17 : q11EdgeS001G027082P01AtanShifted.hi = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90029246cfccc78c
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P01AtanSeries.lo) = q11EdgeS001G027082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P01AtanSeries.hi) = q11EdgeS001G027082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e263a999dae2f418 : q11EdgeS001G027082P01AtanPositive.lo = N3.frac (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27cd4b0d25e396ac : q11EdgeS001G027082P01AtanPositive.hi = N3.frac (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P01AtanPositive_exact : atanP q11EdgeS001G027082P01AtanMagnitude = q11EdgeS001G027082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P01AtanMagnitude q11EdgeS001G027082P01AtanReduced q11EdgeS001G027082P01AtanShifted q11EdgeS001G027082P01AtanPositive
    q11EdgeS001G027082P01AtanReduced_exact q11EdgeS001G027082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01AtanMagnitude = N3.frac (317185902234037589927) (18541183943750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18541183943750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18541183943749999999 rfl
  have hInt7 : (1 : Int) * 18541183943750000000 < (317185902234037589927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298644718290287589926 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P01AtanShifted.lo = N3.frac (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1546b1391243b88
  have hBridge24 : q11EdgeS001G027082P01AtanShifted.hi = N3.frac (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90029246cfccc78c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (24489027130512814803249781973572124284673526656614915661327314698577134112354300296563821716737001420504865719315479351175708412631564071865730618945795703 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P01AtanShifted.hi) = N3.frac (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (24489027130131354905421794107608654307579063882730625131234263528976944065513496139354936837897638773477832641140325514800518101615399191968769550392134025 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P01AtanShifted.lo) = N3.frac (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P01AtanPositive.lo = N3.frac (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e263a999dae2f418
  have hBridge46 : q11EdgeS001G027082P01AtanPositive.hi = N3.frac (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27cd4b0d25e396ac
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P01AtanShifted.hi) = q11EdgeS001G027082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P01AtanShifted.lo) = q11EdgeS001G027082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P01AtanValue_exact : atanI q11EdgeS001G027082P01AtanArgument = q11EdgeS001G027082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P01AtanArgument q11EdgeS001G027082P01AtanMagnitude q11EdgeS001G027082P01AtanPositive q11EdgeS001G027082P01AtanValue
    q11EdgeS001G027082P01AtanMagnitude_exact q11EdgeS001G027082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01AtanArgument = N3.frac (317185902234037589927) (18541183943750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18541183943750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18541183943749999999 rfl
  have hInt7 : (0 : Int) * 18541183943750000000 ≤ (317185902234037589927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317185902234037589927 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P01AtanPositive.lo = N3.frac (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e263a999dae2f418
  have hBridge10 : q11EdgeS001G027082P01AtanPositive.hi = N3.frac (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27cd4b0d25e396ac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662909646351 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30282934979806350040245312006214336547928673993126875673494880334351560661818521229156109576844313651509287273739699678250477008375017629524226610673331749133473697234944 rfl
  have hInt13 : (60493789654957155448530323568676767205258189947944630070446082680394869745679377666036062528404004300393480470250564977947206533686397762059391764068744069986683945670969 : Int) * 1099511627776 < ((1662909646351 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9715404845682395222000816979679544694366964289210866688233325957936402353331371708321348460487596276567343229332659099584318814408567312448208156379468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P01AtanPositive.lo) = N3.frac (1662909646351) 1099511627776 := root129_rdn_cert (1662909646351 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662909646353 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30283564756698823881354022880801041460657605934648807167425920771401357166246314613658722898004057831159379988795251903316206540520109149131150145277703023354471207927807 rfl
  have hInt17 : (60493789654993534299460065697526374129763396306020718370289786973643734784892117604702023987961351917911662388406504182698443864727318493011493091181630279112744849974983 : Int) * 1099511627776 ≤ (1662909646353 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9714775068789921380892106105092839781638032347688935194302285520886605848903578323818735139327852096917250514277106874518589282263475792841284621775096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G027082P01AtanPositive.hi) = N3.frac (1662909646353) 1099511627776 := root129_rup_cert (1662909646353 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P01AtanValue.lo = N3.frac (1662909646351) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082P01AtanValue.hi = N3.frac (1662909646353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662909646351 : Int) * 1099511627776 = (1662909646351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P01AtanPositive.lo) = q11EdgeS001G027082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662909646353 : Int) * 1099511627776 = (1662909646353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P01AtanPositive.hi) = q11EdgeS001G027082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P01 : EV := ⟨⟨((-455303495765 : Rat) / 1099511627776), ((-227651747881 : Rat) / 549755813888)⟩, ⟨((1554830012397 : Rat) / 2199023255552), ((1554830012399 : Rat) / 2199023255552)⟩, ⟨((1662909646351 : Rat) / 1099511627776), ((1662909646353 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082P01AtU_exact : edge q11EdgeS001G027082P01U q11EdgeS001G027082Y = q11EdgeS001G027082P01 := by
  refine q11Edge082_exact q11EdgeS001G027082P01U q11EdgeS001G027082Y q11EdgeS001G027082P01LogArgument q11EdgeS001G027082P01AtanArgument q11EdgeS001G027082P01LogValue q11EdgeS001G027082P01AtanValue q11EdgeS001G027082P01
    q11EdgeS001G027082P01LogArgument_exact q11EdgeS001G027082P01AtanArgument_exact q11EdgeS001G027082P01LogValue_exact q11EdgeS001G027082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P01U = N3.frac (317185902234037589927) (156669550201756302500) := rfl
  have hBridge5 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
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
  have hInt17 : 0 < (156669550201756302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156669550201756302499 rfl
  have hInt18 : (0 : Int) * 156669550201756302500 ≤ (317185902234037589927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317185902234037589927 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P01LogValue.lo = N3.frac (1554830012397) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082P01LogValue.hi = N3.frac (1554830012399) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1554830012397 : Int) * (2199023255552 : Int) = (1554830012397 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) = N3.frac (1554830012397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1554830012399 : Int) * (2199023255552 : Int) = (1554830012399 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) = N3.frac (1554830012399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P01AtanValue.lo = N3.frac (1662909646351) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082P01AtanValue.hi = N3.frac (1662909646353) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1554830012397 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644193243155 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) - (1 : Rat)) = N3.frac (-644193243155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68903996866106728550336823296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317185902234037589927 : Int) * (-644193243155 : Int) * (68903996866106728550336823296000 : Int) = (-40865803008637886977050817939937 : Int) * 156669550201756302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) - (1 : Rat))) = N3.frac (-40865803008637886977050817939937) (68903996866106728550336823296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1662909646351 : Int) * (2153249902065835267198025728 : Int) = (385403920435376899709453125 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.lo) = N3.frac (385403920435376899709453125) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68903996866106728550336823296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68903996866106728550336823296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-40865803008637886977050817939937 : Int) * 2153249902065835267198025728 + (385403920435376899709453125 : Int) * 68903996866106728550336823296000) * (68903996866106728550336823296000 : Int) = (-28532877554705826186348317939937 : Int) * 68903996866106728550336823296000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.lo)) = N3.frac (-28532877554705826186348317939937) (68903996866106728550336823296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1554830012399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644193243153 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) - (1 : Rat)) = N3.frac (-644193243153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317185902234037589927 : Int) * (-644193243153 : Int) * (344519984330533642751684116480000 : Int) = (-204329015042555063080786014519831 : Int) * 156669550201756302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) - (1 : Rat))) = N3.frac (-204329015042555063080786014519831) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1662909646353 : Int) * (2153249902065835267198025728 : Int) = (385403920435840429308046875 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.hi) = N3.frac (385403920435840429308046875) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-204329015042555063080786014519831 : Int) * 2153249902065835267198025728 + (385403920435840429308046875 : Int) * 344519984330533642751684116480000) * (344519984330533642751684116480000 : Int) = (-142664387772820594391498514519831 : Int) * 344519984330533642751684116480000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.hi)) = N3.frac (-142664387772820594391498514519831) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68903996866106728550336823296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-455303495765 : Int) * 68903996866106728550336823296000 ≤ (-28532877554705826186348317939937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11100715573521047414175472549888 rfl
  have hInt80 : (-28532877554705826186348317939937 : Int) * 1099511627776 < ((-455303495765 : Int)+1) * 68903996866106728550336823296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57803281292585681136161350746111 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.lo))) = N3.frac (-455303495765) 1099511627776 := root129_rdn_cert (-455303495765 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344519984330533642751684116480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-455303495762 : Int)-1) * 344519984330533642751684116480000 < (-142664387772820594391498514519831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145507773907976873280724631814143 rfl
  have hInt84 : (-142664387772820594391498514519831 : Int) * 1099511627776 ≤ (-455303495762 : Int) * 344519984330533642751684116480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199012210422556769470959484665856 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.hi))) = N3.frac (-455303495762) 1099511627776 := root129_rup_cert (-455303495762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P01.g.lo = N3.frac (-455303495765) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-455303495765 : Int) * 1099511627776 = (-455303495765 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.lo))) = q11EdgeS001G027082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P01.g.hi = N3.frac (-227651747881) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-455303495762 : Int) * 549755813888 = (-227651747881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P01AtanValue.hi))) = q11EdgeS001G027082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P01.l.lo = N3.frac (1554830012397) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1554830012397 : Int) * 2199023255552 = (1554830012397 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.lo) = q11EdgeS001G027082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P01.l.hi = N3.frac (1554830012399) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1554830012399 : Int) * 2199023255552 = (1554830012399 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P01LogValue.hi) = q11EdgeS001G027082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P01.a.lo = N3.frac (1662909646351) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1662909646351 : Int) * 1099511627776 = (1662909646351 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082P01AtanValue.lo = q11EdgeS001G027082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P01.a.hi = N3.frac (1662909646353) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1662909646353 : Int) * 1099511627776 = (1662909646353 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082P01AtanValue.hi = q11EdgeS001G027082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P01_exact : edge (q11EdgeS001G027082X - pinnedEdge 1) q11EdgeS001G027082Y = q11EdgeS001G027082P01 := by
  rw [q11EdgeS001G027082P01U_exact]
  exact q11EdgeS001G027082P01AtU_exact

end Li2Lean.P0.Q11Data
end
