/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082P08U : Rat := ((5621368794766160067551 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082P08LogArgument : Rat := ((34607807778701832263989748056097752883137601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082P08AtanArgument : Rat := ((5621368794766160067551 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082P08U_exact : q11EdgeS003G024082X - pinnedEdge 8 = q11EdgeS003G024082P08U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (40 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (5621368794766160067551 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 8) = N3.frac (5621368794766160067551) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P08U = N3.frac (5621368794766160067551) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5621368794766160067551 : Int) * 5114720186568947245000 = (5621368794766160067551 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 8) = q11EdgeS003G024082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P08LogArgument_exact : q11EdgeS003G024082P08U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P08LogArgument := by
  have hBridge1 : q11EdgeS003G024082P08U = N3.frac (5621368794766160067551) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5621368794766160067551 : Int) * (5621368794766160067551 : Int) * (26160362586895886513864876107593090025000000 : Int) = (31599787126770751026467248056097752883137601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082P08U * q11EdgeS003G024082P08U) = N3.frac (31599787126770751026467248056097752883137601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08U ^ 2) = (q11EdgeS003G024082P08U * q11EdgeS003G024082P08U) := pow_two q11EdgeS003G024082P08U
  have hBridge8 : (q11EdgeS003G024082P08U ^ 2) = N3.frac (31599787126770751026467248056097752883137601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((31599787126770751026467248056097752883137601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (34607807778701832263989748056097752883137601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P08U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P08LogArgument = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34607807778701832263989748056097752883137601 : Int) * 26160362586895886513864876107593090025000000 = (34607807778701832263989748056097752883137601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P08U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P08AtanArgument_exact : q11EdgeS003G024082P08U / q11EdgeS003G024082Y = q11EdgeS003G024082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P08U = N3.frac (5621368794766160067551) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5621368794766160067551 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (5621368794766160067551 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P08U / q11EdgeS003G024082Y) = N3.frac (5621368794766160067551) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P08AtanArgument = N3.frac (5621368794766160067551) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621368794766160067551 : Int) * 1734364624850000000000 = (5621368794766160067551 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P08U / q11EdgeS003G024082Y) = q11EdgeS003G024082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P08LogK : Int := 0
def q11EdgeS003G024082P08LogDown : Rat := ((363638758237 : Rat) / 274877906944)
def q11EdgeS003G024082P08LogUp : Rat := ((1454555032949 : Rat) / 1099511627776)
def q11EdgeS003G024082P08LogY : Rat := ((88760851293 : Rat) / 638516665181)
theorem q11EdgeS003G024082P08LogK_exact : logRed q11EdgeS003G024082P08LogArgument = q11EdgeS003G024082P08LogK := by
  have hBridge1 : q11EdgeS003G024082P08LogArgument = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11406958015966471871980286796934567974622401 : Int) * 34607807778701832263989748056097752883137601 + (-15090379922869866324639593079751743297473924 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P08LogArgument.num = (34607807778701832263989748056097752883137601 : Int) ∧ q11EdgeS003G024082P08LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (11406958015966471871980286796934567974622401) (-15090379922869866324639593079751743297473924) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34607807778701832263989748056097752883137601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34607807778701832263989748056097752883137601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34607807778701832263989748056097752883137601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34607807778701832263989748056097752883137601 : Int) * 1 * (26160362586895886513864876107593090025000000 : Int) = (34607807778701832263989748056097752883137601 : Int) * 26160362586895886513864876107593090025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P08LogArgument / pow2z (0 : Int)) = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34607807778701832263989748056097752883137601 : Int) * 3 ≤ (4 : Int) * 26160362586895886513864876107593090025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818027011478049263490260262079101450587197 rfl
  have hBridge42 : (q11EdgeS003G024082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt45 : (2 : Int) * 26160362586895886513864876107593090025000000 ≤ (34607807778701832263989748056097752883137601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51502698162313723764239491953107078599412803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34607807778701832263989748056097752883137601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G024082P08LogDown_exact : rdn (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK) = q11EdgeS003G024082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogArgument = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34607807778701832263989748056097752883137601 : Int) * 1 * (26160362586895886513864876107593090025000000 : Int) = (34607807778701832263989748056097752883137601 : Int) * 26160362586895886513864876107593090025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK) = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26160362586895886513864876107593090025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1454555032948 : Int) * 26160362586895886513864876107593090025000000 ≤ (34607807778701832263989748056097752883137601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5393655512689507836166980823415634001605376 rfl
  have hInt18 : (34607807778701832263989748056097752883137601 : Int) * 1099511627776 < ((1454555032948 : Int)+1) * 26160362586895886513864876107593090025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20766707074206378677697895284177456023394623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK)) = N3.frac (1454555032948) 1099511627776 := root129_rdn_cert (1454555032948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P08LogDown = N3.frac (363638758237) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1454555032948 : Int) * 274877906944 = (363638758237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK)) = q11EdgeS003G024082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P08LogUp_exact : rup (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK) = q11EdgeS003G024082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogArgument = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34607807778701832263989748056097752883137601 : Int) * 1 * (26160362586895886513864876107593090025000000 : Int) = (34607807778701832263989748056097752883137601 : Int) * 26160362586895886513864876107593090025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK) = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26160362586895886513864876107593090025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1454555032949 : Int)-1) * 26160362586895886513864876107593090025000000 < (34607807778701832263989748056097752883137601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5393655512689507836166980823415634001605375 rfl
  have hInt18 : (34607807778701832263989748056097752883137601 : Int) * 1099511627776 ≤ (1454555032949 : Int) * 26160362586895886513864876107593090025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20766707074206378677697895284177456023394624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK)) = N3.frac (1454555032949) 1099511627776 := root129_rup_cert (1454555032949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P08LogUp = N3.frac (1454555032949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1454555032949 : Int) * 1099511627776 = (1454555032949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P08LogArgument / pow2z q11EdgeS003G024082P08LogK)) = q11EdgeS003G024082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P08LogY_exact : logCoordinate q11EdgeS003G024082P08LogDown = q11EdgeS003G024082P08LogY := by
  have hBridge1 : q11EdgeS003G024082P08LogDown = N3.frac (363638758237) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((363638758237 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (88760851293 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P08LogDown - (1 : Rat)) = N3.frac (88760851293) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((363638758237 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (638516665181 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P08LogDown + (1 : Rat)) = N3.frac (638516665181) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88760851293 : Int) * 274877906944 * (638516665181 : Int) = (88760851293 : Int) * 274877906944 * (638516665181 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P08LogDown - (1 : Rat)) / (q11EdgeS003G024082P08LogDown + (1 : Rat))) = N3.frac (88760851293) (638516665181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P08LogDown = ((q11EdgeS003G024082P08LogDown - (1 : Rat)) / (q11EdgeS003G024082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P08LogDown = N3.frac (88760851293) (638516665181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt23 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88760851293 : Int) * 638516665181 = (88760851293 : Int) * 638516665181 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P08LogDown = q11EdgeS003G024082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P08LogH0 : Rat := ((4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852 : Rat) / 4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385)
def q11EdgeS003G024082P08LogH1 : Rat := ((10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249 : Rat) / 31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355)
def q11EdgeS003G024082P08LogH2 : Rat := ((5291367695355957399892533239679859986405605980412407198209932197007887712 : Rat) / 26091205781090169993582134092217964017396294512777790472084313483912076185)
def q11EdgeS003G024082P08LogH3 : Rat := ((1856359556150117760071025199507168235335714177255 : Rat) / 12799107072440822518447311961933390721163792420317)
def q11EdgeS003G024082P08LogH4 : Rat := ((4555645247352840373337012 : Rat) / 40362649639672660518513339)
def q11EdgeS003G024082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P08LogP1 : Rat := ((7878488722258059771849 : Rat) / 407703531713865257762761)
def q11EdgeS003G024082P08LogP2 : Rat := ((62070584546747435288295074019802757932878801 : Rat) / 166222169771958734005809246258875204170958343121)
def q11EdgeS003G024082P08LogP3 : Rat := ((489022400335515071587925267498694551380422533691522000241828673049 : Rat) / 67769365665169272710602945694072633811418946786435819408011203854317081)
def q11EdgeS003G024082P08LogP4 : Rat := ((3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601 : Rat) / 27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641)
def q11EdgeS003G024082P08LogP5 : Rat := ((30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249 : Rat) / 11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801)
def q11EdgeS003G024082P08LogP6 : Rat := ((239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401 : Rat) / 4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561)
theorem q11EdgeS003G024082P08LogH6_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 6 0 = q11EdgeS003G024082P08LogH6 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P08LogH5_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 5 1 = q11EdgeS003G024082P08LogH5 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7878488722258059771849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 407703531713865257762761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH6)) = q11EdgeS003G024082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 5 0 q11EdgeS003G024082P08LogH6 q11EdgeS003G024082P08LogH5 q11EdgeS003G024082P08LogH6_exact hBridge32
theorem q11EdgeS003G024082P08LogH4_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 4 2 = q11EdgeS003G024082P08LogH4 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH4 = N3.frac (4555645247352840373337012) (40362649639672660518513339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4484738848852517835390371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7878488722258059771849 : Int) * (1 : Int) * (4484738848852517835390371 : Int) = (7878488722258059771849 : Int) * 407703531713865257762761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH5) = N3.frac (7878488722258059771849) (4484738848852517835390371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4484738848852517835390371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40362649639672660518513339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4484738848852517835390371 + (7878488722258059771849 : Int) * 9) * (40362649639672660518513339 : Int) = (4555645247352840373337012 : Int) * 9 * 4484738848852517835390371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH5)) = N3.frac (4555645247352840373337012) (40362649639672660518513339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40362649639672660518513339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40362649639672660518513339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4555645247352840373337012 : Int) * 40362649639672660518513339 = (4555645247352840373337012 : Int) * 40362649639672660518513339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH5)) = q11EdgeS003G024082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 4 1 q11EdgeS003G024082P08LogH5 q11EdgeS003G024082P08LogH4 q11EdgeS003G024082P08LogH5_exact hBridge32
theorem q11EdgeS003G024082P08LogH3_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 3 3 = q11EdgeS003G024082P08LogH3 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH3 = N3.frac (1856359556150117760071025199507168235335714177255) (12799107072440822518447311961933390721163792420317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P08LogH4 = N3.frac (4555645247352840373337012) (40362649639672660518513339) := rfl
  have hInt19 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40362649639672660518513339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1828443867491546074063901708847627245880541774331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7878488722258059771849 : Int) * (4555645247352840373337012 : Int) * (1828443867491546074063901708847627245880541774331 : Int) = (3987955522653098001017641522791569922167486132 : Int) * 407703531713865257762761 * 40362649639672660518513339 := rfl
  have hBridge23 : ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH4) = N3.frac (3987955522653098001017641522791569922167486132) (1828443867491546074063901708847627245880541774331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1828443867491546074063901708847627245880541774331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12799107072440822518447311961933390721163792420317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1828443867491546074063901708847627245880541774331 + (3987955522653098001017641522791569922167486132 : Int) * 7) * (12799107072440822518447311961933390721163792420317 : Int) = (1856359556150117760071025199507168235335714177255 : Int) * 7 * 1828443867491546074063901708847627245880541774331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH4)) = N3.frac (1856359556150117760071025199507168235335714177255) (12799107072440822518447311961933390721163792420317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12799107072440822518447311961933390721163792420317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12799107072440822518447311961933390721163792420317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1856359556150117760071025199507168235335714177255 : Int) * 12799107072440822518447311961933390721163792420317 = (1856359556150117760071025199507168235335714177255 : Int) * 12799107072440822518447311961933390721163792420317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH4)) = q11EdgeS003G024082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 3 2 q11EdgeS003G024082P08LogH4 q11EdgeS003G024082P08LogH3 q11EdgeS003G024082P08LogH4_exact hBridge32
theorem q11EdgeS003G024082P08LogH2_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 2 4 = q11EdgeS003G024082P08LogH2 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH2 = N3.frac (5291367695355957399892533239679859986405605980412407198209932197007887712) (26091205781090169993582134092217964017396294512777790472084313483912076185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P08LogH3 = N3.frac (1856359556150117760071025199507168235335714177255) (12799107072440822518447311961933390721163792420317) := rfl
  have hInt19 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12799107072440822518447311961933390721163792420317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5218241156218033998716426818443592803479258902555558094416862696782415237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7878488722258059771849 : Int) * (1856359556150117760071025199507168235335714177255 : Int) * (5218241156218033998716426818443592803479258902555558094416862696782415237 : Int) = (14625307827584680235221284247253436585269415571369820758613900045094495 : Int) * 407703531713865257762761 * 12799107072440822518447311961933390721163792420317 := rfl
  have hBridge23 : ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH3) = N3.frac (14625307827584680235221284247253436585269415571369820758613900045094495) (5218241156218033998716426818443592803479258902555558094416862696782415237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5218241156218033998716426818443592803479258902555558094416862696782415237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26091205781090169993582134092217964017396294512777790472084313483912076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5218241156218033998716426818443592803479258902555558094416862696782415237 + (14625307827584680235221284247253436585269415571369820758613900045094495 : Int) * 5) * (26091205781090169993582134092217964017396294512777790472084313483912076185 : Int) = (5291367695355957399892533239679859986405605980412407198209932197007887712 : Int) * 5 * 5218241156218033998716426818443592803479258902555558094416862696782415237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH3)) = N3.frac (5291367695355957399892533239679859986405605980412407198209932197007887712) (26091205781090169993582134092217964017396294512777790472084313483912076185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26091205781090169993582134092217964017396294512777790472084313483912076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26091205781090169993582134092217964017396294512777790472084313483912076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5291367695355957399892533239679859986405605980412407198209932197007887712 : Int) * 26091205781090169993582134092217964017396294512777790472084313483912076185 = (5291367695355957399892533239679859986405605980412407198209932197007887712 : Int) * 26091205781090169993582134092217964017396294512777790472084313483912076185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH3)) = q11EdgeS003G024082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 2 3 q11EdgeS003G024082P08LogH3 q11EdgeS003G024082P08LogH2 q11EdgeS003G024082P08LogH3_exact hBridge32
theorem q11EdgeS003G024082P08LogH1_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 1 5 = q11EdgeS003G024082P08LogH1 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH1 = N3.frac (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249) (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P08LogH2 = N3.frac (5291367695355957399892533239679859986405605980412407198209932197007887712) (26091205781090169993582134092217964017396294512777790472084313483912076185) := rfl
  have hInt19 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26091205781090169993582134092217964017396294512777790472084313483912076185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10637476743623680676032857563345061210347755464785054498931953715209385163304471903510863687946785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7878488722258059771849 : Int) * (5291367695355957399892533239679859986405605980412407198209932197007887712 : Int) * (10637476743623680676032857563345061210347755464785054498931953715209385163304471903510863687946785 : Int) = (41687980713182531290798494444287130178386073536146997940848385167010265907999998887412130619488 : Int) * 407703531713865257762761 * 26091205781090169993582134092217964017396294512777790472084313483912076185 := rfl
  have hBridge23 : ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH2) = N3.frac (41687980713182531290798494444287130178386073536146997940848385167010265907999998887412130619488) (10637476743623680676032857563345061210347755464785054498931953715209385163304471903510863687946785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10637476743623680676032857563345061210347755464785054498931953715209385163304471903510863687946785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10637476743623680676032857563345061210347755464785054498931953715209385163304471903510863687946785 + (41687980713182531290798494444287130178386073536146997940848385167010265907999998887412130619488 : Int) * 3) * (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 : Int) = (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249 : Int) * 3 * 10637476743623680676032857563345061210347755464785054498931953715209385163304471903510863687946785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH2)) = N3.frac (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249) (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249 : Int) * 31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 = (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249 : Int) * 31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH2)) = q11EdgeS003G024082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 1 4 q11EdgeS003G024082P08LogH2 q11EdgeS003G024082P08LogH1 q11EdgeS003G024082P08LogH2_exact hBridge32
theorem q11EdgeS003G024082P08LogH0_exact : hsum (q11EdgeS003G024082P08LogY ^ 2) 0 6 = q11EdgeS003G024082P08LogH0 := by
  have hBridge1 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt2 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge6 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge8 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P08LogH0 = N3.frac (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852) (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P08LogH1 = N3.frac (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249) (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355) := rfl
  have hInt19 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7878488722258059771849 : Int) * (10762540685763228269905253046677922600882913685393495492754498870710415961028471900173100079805249 : Int) * (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) = (28264185138543039560214582275524536457172419855547078587813052426100861362678488492619524786824910637701121416430878467 : Int) * 407703531713865257762761 * 31912430230871042028098572690035183631043266394355163496795861145628155489913415710532591063840355 := rfl
  have hBridge23 : ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH1) = N3.frac (28264185138543039560214582275524536457172419855547078587813052426100861362678488492619524786824910637701121416430878467) (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 + (28264185138543039560214582275524536457172419855547078587813052426100861362678488492619524786824910637701121416430878467 : Int) * 1) * (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) = (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852 : Int) * 1 * 4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH1)) = N3.frac (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852) (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852 : Int) * 4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 = (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852 : Int) * 4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P08LogY ^ 2) * q11EdgeS003G024082P08LogH1)) = q11EdgeS003G024082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 0 5 q11EdgeS003G024082P08LogH1 q11EdgeS003G024082P08LogH0 q11EdgeS003G024082P08LogH1_exact hBridge32
theorem q11EdgeS003G024082P08LogP0_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P08LogP0 := by
  have hBridge1 : q11EdgeS003G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P08LogP1_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P08LogP1 := by
  have hBridge1 : q11EdgeS003G024082P08LogP1 = N3.frac (7878488722258059771849) (407703531713865257762761) := rfl
  have hBridge2 : q11EdgeS003G024082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt4 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge8 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge10 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7878488722258059771849 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 1 * 407703531713865257762761 := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogP0 * (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7878488722258059771849 : Int) * 407703531713865257762761 = (7878488722258059771849 : Int) * 407703531713865257762761 := rfl
  have hBridge19 : (q11EdgeS003G024082P08LogP0 * (q11EdgeS003G024082P08LogY ^ 2)) = q11EdgeS003G024082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 0 q11EdgeS003G024082P08LogP0 q11EdgeS003G024082P08LogP1 q11EdgeS003G024082P08LogP0_exact hBridge19
theorem q11EdgeS003G024082P08LogP2_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P08LogP2 := by
  have hBridge1 : q11EdgeS003G024082P08LogP2 = N3.frac (62070584546747435288295074019802757932878801) (166222169771958734005809246258875204170958343121) := rfl
  have hBridge2 : q11EdgeS003G024082P08LogP1 = N3.frac (7878488722258059771849) (407703531713865257762761) := rfl
  have hBridge3 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt4 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge8 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge10 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge9.trans hBridge8
  have hInt11 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166222169771958734005809246258875204170958343121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7878488722258059771849 : Int) * (7878488722258059771849 : Int) * (166222169771958734005809246258875204170958343121 : Int) = (62070584546747435288295074019802757932878801 : Int) * 407703531713865257762761 * 407703531713865257762761 := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogP1 * (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (62070584546747435288295074019802757932878801) (166222169771958734005809246258875204170958343121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166222169771958734005809246258875204170958343121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166222169771958734005809246258875204170958343121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62070584546747435288295074019802757932878801 : Int) * 166222169771958734005809246258875204170958343121 = (62070584546747435288295074019802757932878801 : Int) * 166222169771958734005809246258875204170958343121 := rfl
  have hBridge19 : (q11EdgeS003G024082P08LogP1 * (q11EdgeS003G024082P08LogY ^ 2)) = q11EdgeS003G024082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 1 q11EdgeS003G024082P08LogP1 q11EdgeS003G024082P08LogP2 q11EdgeS003G024082P08LogP1_exact hBridge19
theorem q11EdgeS003G024082P08LogP3_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P08LogP3 := by
  have hBridge1 : q11EdgeS003G024082P08LogP3 = N3.frac (489022400335515071587925267498694551380422533691522000241828673049) (67769365665169272710602945694072633811418946786435819408011203854317081) := rfl
  have hBridge2 : q11EdgeS003G024082P08LogP2 = N3.frac (62070584546747435288295074019802757932878801) (166222169771958734005809246258875204170958343121) := rfl
  have hBridge3 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt4 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge8 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge10 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge9.trans hBridge8
  have hInt11 : (166222169771958734005809246258875204170958343121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67769365665169272710602945694072633811418946786435819408011203854317081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62070584546747435288295074019802757932878801 : Int) * (7878488722258059771849 : Int) * (67769365665169272710602945694072633811418946786435819408011203854317081 : Int) = (489022400335515071587925267498694551380422533691522000241828673049 : Int) * 166222169771958734005809246258875204170958343121 * 407703531713865257762761 := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogP2 * (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (489022400335515071587925267498694551380422533691522000241828673049) (67769365665169272710602945694072633811418946786435819408011203854317081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67769365665169272710602945694072633811418946786435819408011203854317081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67769365665169272710602945694072633811418946786435819408011203854317081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489022400335515071587925267498694551380422533691522000241828673049 : Int) * 67769365665169272710602945694072633811418946786435819408011203854317081 = (489022400335515071587925267498694551380422533691522000241828673049 : Int) * 67769365665169272710602945694072633811418946786435819408011203854317081 := rfl
  have hBridge19 : (q11EdgeS003G024082P08LogP2 * (q11EdgeS003G024082P08LogY ^ 2)) = q11EdgeS003G024082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 2 q11EdgeS003G024082P08LogP2 q11EdgeS003G024082P08LogP3 q11EdgeS003G024082P08LogP2_exact hBridge19
theorem q11EdgeS003G024082P08LogP4_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P08LogP4 := by
  have hBridge1 : q11EdgeS003G024082P08LogP4 = N3.frac (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601) (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641) := rfl
  have hBridge2 : q11EdgeS003G024082P08LogP3 = N3.frac (489022400335515071587925267498694551380422533691522000241828673049) (67769365665169272710602945694072633811418946786435819408011203854317081) := rfl
  have hBridge3 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt4 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge8 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge10 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge9.trans hBridge8
  have hInt11 : (67769365665169272710602945694072633811418946786435819408011203854317081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489022400335515071587925267498694551380422533691522000241828673049 : Int) * (7878488722258059771849 : Int) * (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 : Int) = (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601 : Int) * 67769365665169272710602945694072633811418946786435819408011203854317081 * 407703531713865257762761 := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogP3 * (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601) (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601 : Int) * 27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 = (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601 : Int) * 27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 := rfl
  have hBridge19 : (q11EdgeS003G024082P08LogP3 * (q11EdgeS003G024082P08LogY ^ 2)) = q11EdgeS003G024082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 3 q11EdgeS003G024082P08LogP3 q11EdgeS003G024082P08LogP4 q11EdgeS003G024082P08LogP3_exact hBridge19
theorem q11EdgeS003G024082P08LogP5_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P08LogP5 := by
  have hBridge1 : q11EdgeS003G024082P08LogP5 = N3.frac (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249) (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801) := rfl
  have hBridge2 : q11EdgeS003G024082P08LogP4 = N3.frac (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601) (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641) := rfl
  have hBridge3 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt4 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge8 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge10 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge9.trans hBridge8
  have hInt11 : (27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3852757465974921516626125211793179069447483874117892352969781156400742283571571355197601 : Int) * (7878488722258059771849 : Int) * (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 : Int) = (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249 : Int) * 27629809723697871885799630034662496650253910298142998698524555104439961463128498450677568020641 * 407703531713865257762761 := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogP4 * (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249) (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249 : Int) * 11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 = (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249 : Int) * 11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 := rfl
  have hBridge19 : (q11EdgeS003G024082P08LogP4 * (q11EdgeS003G024082P08LogY ^ 2)) = q11EdgeS003G024082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 4 q11EdgeS003G024082P08LogP4 q11EdgeS003G024082P08LogP5 q11EdgeS003G024082P08LogP4_exact hBridge19
theorem q11EdgeS003G024082P08LogP6_exact : (q11EdgeS003G024082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P08LogP6 := by
  have hBridge1 : q11EdgeS003G024082P08LogP6 = N3.frac (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401) (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561) := rfl
  have hBridge2 : q11EdgeS003G024082P08LogP5 = N3.frac (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249) (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801) := rfl
  have hBridge3 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hInt4 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge8 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge10 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge9.trans hBridge8
  have hInt11 : (11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30353906245278959616233082598608641627556711068350702416324433984247489696359385741455282524740638654372134249 : Int) * (7878488722258059771849 : Int) * (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 : Int) = (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401 : Int) * 11264771004933717985369759522392492280267864959474510709999986867878994946748398232033324840602417109298141230729149801 * 407703531713865257762761 := rfl
  have hBridge15 : (q11EdgeS003G024082P08LogP5 * (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401) (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401 : Int) * 4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 = (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401 : Int) * 4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 := rfl
  have hBridge19 : (q11EdgeS003G024082P08LogP5 * (q11EdgeS003G024082P08LogY ^ 2)) = q11EdgeS003G024082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08LogY ^ 2) 5 q11EdgeS003G024082P08LogP5 q11EdgeS003G024082P08LogP6 q11EdgeS003G024082P08LogP5_exact hBridge19
def q11EdgeS003G024082P08LogPositive : QI := ⟨((307680657777 : Rat) / 1099511627776), ((307680657811 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P08LogPositive_exact : logPos q11EdgeS003G024082P08LogArgument q11EdgeS003G024082P08LogK = q11EdgeS003G024082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P08LogArgument q11EdgeS003G024082P08LogK q11EdgeS003G024082P08LogDown q11EdgeS003G024082P08LogUp q11EdgeS003G024082P08LogY q11EdgeS003G024082P08LogH0 q11EdgeS003G024082P08LogP6 q11EdgeS003G024082P08LogPositive
    q11EdgeS003G024082P08LogDown_exact q11EdgeS003G024082P08LogUp_exact q11EdgeS003G024082P08LogY_exact q11EdgeS003G024082P08LogH0_exact q11EdgeS003G024082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P08LogDown = N3.frac (363638758237) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G024082P08LogUp = N3.frac (1454555032949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P08LogY = N3.frac (88760851293) (638516665181) := rfl
  have hBridge7 : q11EdgeS003G024082P08LogH0 = N3.frac (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852) (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385) := rfl
  have hBridge8 : q11EdgeS003G024082P08LogP6 = N3.frac (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401) (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (363638758237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363638758236 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (638516665181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638516665180 rfl
  have hInt15 : (0 : Int) * 638516665181 ≤ (88760851293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88760851293 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G024082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88760851293 : Int) * (4365201022038024463927571998396634064360300429253233701937807996559513915860811807825449588418755497717485495247153551852 : Int) * (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) = (387458958781168705234171260872234470618422817573750343657077661517005270310085630960653224618505211745027930969517054697472136744636 : Int) * 638516665181 * 4336936836899481424367357416121109527903128009397686623349994944133413054498133319332830063631930587079784373830722673385 := rfl
  have hBridge21 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0) = N3.frac (387458958781168705234171260872234470618422817573750343657077661517005270310085630960653224618505211745027930969517054697472136744636) (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (387458958781168705234171260872234470618422817573750343657077661517005270310085630960653224618505211745027930969517054697472136744636 : Int) * (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) = (774917917562337410468342521744468941236845635147500687314155323034010540620171261921306449237010423490055861939034109394944273489272 : Int) * 1 * 2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) = N3.frac (774917917562337410468342521744468941236845635147500687314155323034010540620171261921306449237010423490055861939034109394944273489272) (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2932507138076884612877779937985131720046914884552385868471293141537126319281972419614521142022580870400637670645636737435815273860213224717218248042326541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88760851293 : Int) * (239142908029908771200768413928357829846648190670660669017397597148202949676717594273896532608842541523118521580862263108640138956401 : Int) * (2932507138076884612877779937985131720046914884552385868471293141537126319281972419614521142022580870400637670645636737435815273860213224717218248042326541 : Int) = (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * 638516665181 * 4592686922659423900668942151986045956274987069392485173290274773285027079625842683686640530009187676360764524798015034497767654374560888360561 := rfl
  have hBridge31 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) = N3.frac (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493) (2932507138076884612877779937985131720046914884552385868471293141537126319281972419614521142022580870400637670645636737435815273860213224717218248042326541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (638516665181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88760851293 : Int) * (88760851293 : Int) * (407703531713865257762761 : Int) = (7878488722258059771849 : Int) * 638516665181 * 638516665181 := rfl
  have hBridge36 : (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) = N3.frac (7878488722258059771849) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G024082P08LogY ^ 2) = (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogY) := pow_two q11EdgeS003G024082P08LogY
  have hBridge38 : (q11EdgeS003G024082P08LogY ^ 2) = N3.frac (7878488722258059771849) (407703531713865257762761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 407703531713865257762761 - (7878488722258059771849 : Int) * 1) * (407703531713865257762761 : Int) = (399825042991607197990912 : Int) * 1 * 407703531713865257762761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2)) = N3.frac (399825042991607197990912) (407703531713865257762761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2932507138076884612877779937985131720046914884552385868471293141537126319281972419614521142022580870400637670645636737435815273860213224717218248042326541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (407703531713865257762761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2875839185463968165716710134264229238441952327015826889061984662461835838708041471598143306487125206511182817407682480305984572383882014566857109166620672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (399825042991607197990912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * 407703531713865257762761 * (2875839185463968165716710134264229238441952327015826889061984662461835838708041471598143306487125206511182817407682480305984572383882014566857109166620672 : Int) = (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * 2932507138076884612877779937985131720046914884552385868471293141537126319281972419614521142022580870400637670645636737435815273860213224717218248042326541 * (399825042991607197990912 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))) = N3.frac (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493) (2875839185463968165716710134264229238441952327015826889061984662461835838708041471598143306487125206511182817407682480305984572383882014566857109166620672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2875839185463968165716710134264229238441952327015826889061984662461835838708041471598143306487125206511182817407682480305984572383882014566857109166620672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * (1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 : Int) = (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * 1 * 2875839185463968165716710134264229238441952327015826889061984662461835838708041471598143306487125206511182817407682480305984572383882014566857109166620672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2)))) = N3.frac (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493) (1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G024082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G024082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G024082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G024082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1454555032949 : Int) * 274877906944 - (363638758237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G024082P08LogUp - q11EdgeS003G024082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1454555032948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (363638758237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1454555032948 : Int) = (1 : Int) * 1099511627776 * (363638758237 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G024082P08LogUp - q11EdgeS003G024082P08LogDown) / q11EdgeS003G024082P08LogDown) = N3.frac (1) (1454555032948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((774917917562337410468342521744468941236845635147500687314155323034010540620171261921306449237010423490055861939034109394944273489272 : Int) * 1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 - (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * 2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685) * (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) = (154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227 : Int) * 2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 * 1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) = N3.frac (154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227) (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G024082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227 : Int) * 1 + (0 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) * (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) = (154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogK : Rat) * L2.lo)) = N3.frac (154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227) (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((774917917562337410468342521744468941236845635147500687314155323034010540620171261921306449237010423490055861939034109394944273489272 : Int) * 1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 + (21226528097418308036907766236026439290710537046606021580717120550327162898439092809702038442561798164985700815652926610501447277359965371476493 : Int) * 2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685) * (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) = (154915794860336352150315160752784830502204159127247336457740337981096117009941801793888786372641899163011133546130613624240887297919001383826305379211197837 : Int) * 2769206446197691386795300930015159784174350564179165691157531178321277303513759098649940808041240347491055443558947287613035264907685 * 1437919592731984082858355067132114619220976163507913444530992331230917919354020735799071653243562603255591408703841240152992286191941007283428554583310336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) = N3.frac (154915794860336352150315160752784830502204159127247336457740337981096117009941801793888786372641899163011133546130613624240887297919001383826305379211197837) (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1454555032948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((154915794860336352150315160752784830502204159127247336457740337981096117009941801793888786372641899163011133546130613624240887297919001383826305379211197837 : Int) * 1454555032948 + (1 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) * (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) = (154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 * 1454555032948 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogUp - q11EdgeS003G024082P08LogDown) / q11EdgeS003G024082P08LogDown)) = N3.frac (154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157) (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G024082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157 : Int) * 1 + (0 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) * (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Int) = (154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogUp - q11EdgeS003G024082P08LogDown) / q11EdgeS003G024082P08LogDown)) + ((q11EdgeS003G024082P08LogK : Rat) * L2.hi)) = N3.frac (154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157) (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (307680657777 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 ≤ (154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78497731272607428074935516847502119177415357863899669527064552317640329073771182275021294431900649415154367988102091003808957672235915878243507913130770432 rfl
  have hInt114 : (154915794843991925515303063564365850500463800873400222931853701363943934186189886362090684909171329562238548959091623996188133807832886980259132043174298227 : Int) * 1099511627776 < ((307680657777 : Int)+1) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475101311929206443825531183998362009222660465086647006617367495206263069877526801007621292066870952838248324362876786455093072511661371925876485601443708927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogK : Rat) * L2.lo))) = N3.frac (307680657777) 1099511627776 := root129_rdn_cert (307680657777 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((307680657811 : Int)-1) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 < (154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199087086721768189488133140452749742945380993804153744946147169401990342245936798280986831386193253056499947080980411412003209548506117044799379052777439231 rfl
  have hInt118 : (154915794860716948986228487730608405021912751001079120586866375284394895659381489160274023531513065035743067661706605905284357776270549939540647892301430157 : Int) * 1099511627776 ≤ (307680657811 : Int) * 553599043201813871900466700845864128400075822950546676144432047523903398951297983282642586498771602253402692350978877458902030183897287804119993514574479360 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354511956480045682412333560393114385454694829146392931198284878121913056705361185001655755112578349196902745269998466046898820635391170759320614461797040128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogUp - q11EdgeS003G024082P08LogDown) / q11EdgeS003G024082P08LogDown)) + ((q11EdgeS003G024082P08LogK : Rat) * L2.hi))) = N3.frac (307680657811) 1099511627776 := root129_rup_cert (307680657811 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G024082P08LogPositive.lo = N3.frac (307680657777) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G024082P08LogPositive.hi = N3.frac (307680657811) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (307680657777 : Int) * 1099511627776 = (307680657777 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogK : Rat) * L2.lo))) = q11EdgeS003G024082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (307680657811 : Int) * 1099511627776 = (307680657811 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P08LogY * q11EdgeS003G024082P08LogP6) / ((1 : Rat) - (q11EdgeS003G024082P08LogY ^ 2))))) + ((q11EdgeS003G024082P08LogUp - q11EdgeS003G024082P08LogDown) / q11EdgeS003G024082P08LogDown)) + ((q11EdgeS003G024082P08LogK : Rat) * L2.hi))) = q11EdgeS003G024082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G024082P08LogValue : QI := ⟨((307680657777 : Rat) / 1099511627776), ((307680657811 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P08LogValue_exact : logI q11EdgeS003G024082P08LogArgument = q11EdgeS003G024082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P08LogArgument q11EdgeS003G024082P08LogK q11EdgeS003G024082P08LogPositive q11EdgeS003G024082P08LogValue q11EdgeS003G024082P08LogK_exact q11EdgeS003G024082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P08LogArgument = N3.frac (34607807778701832263989748056097752883137601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (34607807778701832263989748056097752883137601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34607807778701832263989748056097752883137600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P08LogPositive.lo = N3.frac (307680657777) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082P08LogPositive.hi = N3.frac (307680657811) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082P08LogValue.lo = N3.frac (307680657777) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082P08LogValue.hi = N3.frac (307680657811) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (307680657777 : Int) * 1099511627776 = (307680657777 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082P08LogPositive.lo = q11EdgeS003G024082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (307680657811 : Int) * 1099511627776 = (307680657811 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082P08LogPositive.hi = q11EdgeS003G024082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P08AtanMagnitude : Rat := ((5621368794766160067551 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082P08AtanReduced : Rat := ((1734364624850000000000 : Rat) / 5621368794766160067551)
def q11EdgeS003G024082P08AtanRatio : Rat := ((1316089704633839932449 : Rat) / 24219839803914640270204)
def q11EdgeS003G024082P08AtanDown : Rat := ((59746717779 : Rat) / 1099511627776)
def q11EdgeS003G024082P08AtanUp : Rat := ((14936679445 : Rat) / 274877906944)
def q11EdgeS003G024082P08AtanIndex : Nat := 1
theorem q11EdgeS003G024082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P08AtanArgument = q11EdgeS003G024082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P08AtanArgument = N3.frac (5621368794766160067551) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (5621368794766160067551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5621368794766160067551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P08AtanMagnitude = N3.frac (5621368794766160067551) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5621368794766160067551 : Int) * 1734364624850000000000 = (5621368794766160067551 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P08AtanArgument = q11EdgeS003G024082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P08AtanMagnitude = q11EdgeS003G024082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P08AtanMagnitude = N3.frac (5621368794766160067551) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (5621368794766160067551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3887004169916160067550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (5621368794766160067551 : Int) = (1734364624850000000000 : Int) * 1 * (5621368794766160067551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P08AtanMagnitude) = N3.frac (1734364624850000000000) (5621368794766160067551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P08AtanReduced = N3.frac (1734364624850000000000) (5621368794766160067551) := rfl
  have hInt14 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 5621368794766160067551 = (1734364624850000000000 : Int) * 5621368794766160067551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P08AtanMagnitude) = q11EdgeS003G024082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P08AtanIndex_exact : atIdx q11EdgeS003G024082P08AtanReduced = q11EdgeS003G024082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P08AtanReduced = N3.frac (1734364624850000000000) (5621368794766160067551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5621368794766160067551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5621368794766160067550 rfl
  have hInt12 : (1 : Int) * 5621368794766160067551 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8253548204033839932449 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5621368794766160067551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5621368794766160067550 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1734364624850000000000 : Int) * 8 < (3 : Int) * 5621368794766160067551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2989189385498480202652 rfl
  have hBridge25 : q11EdgeS003G024082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P08AtanIndex]
theorem q11EdgeS003G024082P08AtanRatio_exact : (q11EdgeS003G024082P08AtanReduced - (q11EdgeS003G024082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P08AtanReduced * ((q11EdgeS003G024082P08AtanIndex : Rat) / 4)) = q11EdgeS003G024082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P08AtanReduced = N3.frac (1734364624850000000000) (5621368794766160067551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22485475179064640270204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (1 : Int) * 5621368794766160067551) * (22485475179064640270204 : Int) = (1316089704633839932449 : Int) * 5621368794766160067551 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P08AtanReduced - ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1316089704633839932449) (22485475179064640270204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (1 : Int) * (5621368794766160067551 : Int) = (433591156212500000000 : Int) * 5621368794766160067551 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P08AtanReduced * ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (433591156212500000000) (5621368794766160067551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5621368794766160067551 + (433591156212500000000 : Int) * 1) * (5621368794766160067551 : Int) = (6054959950978660067551 : Int) * 1 * 5621368794766160067551 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P08AtanReduced * ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6054959950978660067551) (5621368794766160067551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22485475179064640270204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5621368794766160067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24219839803914640270204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6054959950978660067551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1316089704633839932449 : Int) * 5621368794766160067551 * (24219839803914640270204 : Int) = (1316089704633839932449 : Int) * 22485475179064640270204 * (6054959950978660067551 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P08AtanReduced - ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P08AtanReduced * ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1316089704633839932449) (24219839803914640270204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P08AtanRatio = N3.frac (1316089704633839932449) (24219839803914640270204) := rfl
  have hInt35 : (24219839803914640270204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24219839803914640270204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1316089704633839932449 : Int) * 24219839803914640270204 = (1316089704633839932449 : Int) * 24219839803914640270204 := rfl
  have hBridge38 : ((q11EdgeS003G024082P08AtanReduced - ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P08AtanReduced * ((q11EdgeS003G024082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P08AtanDown_exact : rdn q11EdgeS003G024082P08AtanRatio = q11EdgeS003G024082P08AtanDown := by
  have hBridge1 : q11EdgeS003G024082P08AtanRatio = N3.frac (1316089704633839932449) (24219839803914640270204) := rfl
  have hInt2 : 0 < (24219839803914640270204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59746717779 : Int) * 24219839803914640270204 ≤ (1316089704633839932449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24109682550243181346508 rfl
  have hInt4 : (1316089704633839932449 : Int) * 1099511627776 < ((59746717779 : Int)+1) * 24219839803914640270204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110157253671458923695 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P08AtanRatio) = N3.frac (59746717779) 1099511627776 := root129_rdn_cert (59746717779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59746717779 : Int) * 1099511627776 = (59746717779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P08AtanRatio) = q11EdgeS003G024082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P08AtanUp_exact : rup q11EdgeS003G024082P08AtanRatio = q11EdgeS003G024082P08AtanUp := by
  have hBridge1 : q11EdgeS003G024082P08AtanRatio = N3.frac (1316089704633839932449) (24219839803914640270204) := rfl
  have hInt2 : 0 < (24219839803914640270204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59746717780 : Int)-1) * 24219839803914640270204 < (1316089704633839932449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24109682550243181346507 rfl
  have hInt4 : (1316089704633839932449 : Int) * 1099511627776 ≤ (59746717780 : Int) * 24219839803914640270204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110157253671458923696 rfl
  have hBridge5 : (rup q11EdgeS003G024082P08AtanRatio) = N3.frac (59746717780) 1099511627776 := root129_rup_cert (59746717780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P08AtanUp = N3.frac (14936679445) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59746717780 : Int) * 274877906944 = (14936679445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P08AtanRatio) = q11EdgeS003G024082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P08AtanH0 : Rat := ((141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G024082P08AtanH1 : Rat := ((117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G024082P08AtanH2 : Rat := ((19394420290790180366787768834524298735771073095043874333193942299098114211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G024082P08AtanH3 : Rat := ((16039685994426833216562677655168496428575003662455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G024082P08AtanH4 : Rat := ((13266056983192649649532367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P08AtanP1 : Rat := ((3569670285363474692841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082P08AtanP2 : Rat := ((12742545946206950845900153711705859296651281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082P08AtanP3 : Rat := ((45486687624053753868875293949341606086164051066875373661364179321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082P08AtanP4 : Rat := ((162372477191195196240935377452367489418325488814997663798712128276776623112740518940961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082P08AtanP5 : Rat := ((579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082P08AtanP6 : Rat := ((2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082P08AtanH6_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 6 0 = q11EdgeS003G024082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P08AtanH5_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 5 1 = q11EdgeS003G024082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3569670285363474692841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH6)) = q11EdgeS003G024082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P08AtanDown ^ 2) 5 0 q11EdgeS003G024082P08AtanH6 q11EdgeS003G024082P08AtanH5 q11EdgeS003G024082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_caaad602a23703de : q11EdgeS003G024082P08AtanH4 = N3.frac (13266056983192649649532367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanH4_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 4 2 = q11EdgeS003G024082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH4 = N3.frac (13266056983192649649532367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caaad602a23703de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3569670285363474692841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3569670285363474692841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH5) = N3.frac (-3569670285363474692841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3569670285363474692841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266056983192649649532367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH5)) = N3.frac (13266056983192649649532367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266056983192649649532367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266056983192649649532367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH5)) = q11EdgeS003G024082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P08AtanDown ^ 2) 4 1 q11EdgeS003G024082P08AtanH5 q11EdgeS003G024082P08AtanH4 q11EdgeS003G024082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1fd31dac257685c5 : q11EdgeS003G024082P08AtanH3 = N3.frac (16039685994426833216562677655168496428575003662455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanH3_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 3 3 = q11EdgeS003G024082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH3 = N3.frac (16039685994426833216562677655168496428575003662455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fd31dac257685c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P08AtanH4 = N3.frac (13266056983192649649532367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caaad602a23703de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3569670285363474692841 : Int) * (13266056983192649649532367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5261716601871269096836500672945255377179187183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH4) = N3.frac (-5261716601871269096836500672945255377179187183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5261716601871269096836500672945255377179187183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039685994426833216562677655168496428575003662455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH4)) = N3.frac (16039685994426833216562677655168496428575003662455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039685994426833216562677655168496428575003662455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039685994426833216562677655168496428575003662455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH4)) = q11EdgeS003G024082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P08AtanDown ^ 2) 3 2 q11EdgeS003G024082P08AtanH4 q11EdgeS003G024082P08AtanH3 q11EdgeS003G024082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7c23bbdc0809251 : q11EdgeS003G024082P08AtanH2 = N3.frac (19394420290790180366787768834524298735771073095043874333193942299098114211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanH2_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 2 4 = q11EdgeS003G024082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH2 = N3.frac (19394420290790180366787768834524298735771073095043874333193942299098114211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7c23bbdc0809251
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P08AtanH3 = N3.frac (16039685994426833216562677655168496428575003662455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fd31dac257685c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3569670285363474692841 : Int) * (16039685994426833216562677655168496428575003662455 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-8179484354409451725700734729560987666249954117586841228745183024140665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH3) = N3.frac (-8179484354409451725700734729560987666249954117586841228745183024140665) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-8179484354409451725700734729560987666249954117586841228745183024140665 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19394420290790180366787768834524298735771073095043874333193942299098114211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH3)) = N3.frac (19394420290790180366787768834524298735771073095043874333193942299098114211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19394420290790180366787768834524298735771073095043874333193942299098114211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19394420290790180366787768834524298735771073095043874333193942299098114211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH3)) = q11EdgeS003G024082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P08AtanDown ^ 2) 2 3 q11EdgeS003G024082P08AtanH3 q11EdgeS003G024082P08AtanH2 q11EdgeS003G024082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_082d498f20bdfc65 : q11EdgeS003G024082P08AtanH1 = N3.frac (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanH1_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 1 5 = q11EdgeS003G024082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH1 = N3.frac (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_082d498f20bdfc65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P08AtanH2 = N3.frac (19394420290790180366787768834524298735771073095043874333193942299098114211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7c23bbdc0809251
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-3569670285363474692841 : Int) * (19394420290790180366787768834524298735771073095043874333193942299098114211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-69231685813884146983136918020047644302509498229276414390990636389771392466189484549165562063451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH2) = N3.frac (-69231685813884146983136918020047644302509498229276414390990636389771392466189484549165562063451) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-69231685813884146983136918020047644302509498229276414390990636389771392466189484549165562063451 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH2)) = N3.frac (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH2)) = q11EdgeS003G024082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P08AtanDown ^ 2) 1 4 q11EdgeS003G024082P08AtanH2 q11EdgeS003G024082P08AtanH1 q11EdgeS003G024082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2bf8b1f199986989 : q11EdgeS003G024082P08AtanH0 = N3.frac (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanH0_exact : hsum (-q11EdgeS003G024082P08AtanDown ^ 2) 0 6 = q11EdgeS003G024082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge8 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (-3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P08AtanH0 = N3.frac (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bf8b1f199986989
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P08AtanH1 = N3.frac (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_082d498f20bdfc65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-3569670285363474692841 : Int) * (117271591918208402090776783085265223370241220234928073103914316521052770740536661797615418095321327 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-139540305662566646410741217364110800879882832844093714672106056034153300767227758042303665695702533839036969196840506669 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH1) = N3.frac (-139540305662566646410741217364110800879882832844093714672106056034153300767227758042303665695702533839036969196840506669) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-139540305662566646410741217364110800879882832844093714672106056034153300767227758042303665695702533839036969196840506669 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH1)) = N3.frac (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P08AtanDown ^ 2)) * q11EdgeS003G024082P08AtanH1)) = q11EdgeS003G024082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P08AtanDown ^ 2) 0 5 q11EdgeS003G024082P08AtanH1 q11EdgeS003G024082P08AtanH0 q11EdgeS003G024082P08AtanH1_exact hBridge33
theorem q11EdgeS003G024082P08AtanP0_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50788cf90b20176f : q11EdgeS003G024082P08AtanP1 = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanP1_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP1 = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50788cf90b20176f
  have hBridge2 : q11EdgeS003G024082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge10 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3569670285363474692841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08AtanP0 * (q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3569670285363474692841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3569670285363474692841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P08AtanP0 * (q11EdgeS003G024082P08AtanDown ^ 2)) = q11EdgeS003G024082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08AtanDown ^ 2) 0 q11EdgeS003G024082P08AtanP0 q11EdgeS003G024082P08AtanP1 q11EdgeS003G024082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30dd0cb8b8ec0f76 : q11EdgeS003G024082P08AtanP2 = N3.frac (12742545946206950845900153711705859296651281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanP2_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP2 = N3.frac (12742545946206950845900153711705859296651281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30dd0cb8b8ec0f76
  have hBridge2 : q11EdgeS003G024082P08AtanP1 = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50788cf90b20176f
  have hBridge3 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge10 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3569670285363474692841 : Int) * (3569670285363474692841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12742545946206950845900153711705859296651281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08AtanP1 * (q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (12742545946206950845900153711705859296651281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12742545946206950845900153711705859296651281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12742545946206950845900153711705859296651281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P08AtanP1 * (q11EdgeS003G024082P08AtanDown ^ 2)) = q11EdgeS003G024082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08AtanDown ^ 2) 1 q11EdgeS003G024082P08AtanP1 q11EdgeS003G024082P08AtanP2 q11EdgeS003G024082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8965ee1bdb34425 : q11EdgeS003G024082P08AtanP3 = N3.frac (45486687624053753868875293949341606086164051066875373661364179321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanP3_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP3 = N3.frac (45486687624053753868875293949341606086164051066875373661364179321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8965ee1bdb34425
  have hBridge2 : q11EdgeS003G024082P08AtanP2 = N3.frac (12742545946206950845900153711705859296651281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30dd0cb8b8ec0f76
  have hBridge3 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge10 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12742545946206950845900153711705859296651281 : Int) * (3569670285363474692841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (45486687624053753868875293949341606086164051066875373661364179321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08AtanP2 * (q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (45486687624053753868875293949341606086164051066875373661364179321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45486687624053753868875293949341606086164051066875373661364179321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (45486687624053753868875293949341606086164051066875373661364179321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P08AtanP2 * (q11EdgeS003G024082P08AtanDown ^ 2)) = q11EdgeS003G024082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08AtanDown ^ 2) 2 q11EdgeS003G024082P08AtanP2 q11EdgeS003G024082P08AtanP3 q11EdgeS003G024082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9439a6e939862ba3 : q11EdgeS003G024082P08AtanP4 = N3.frac (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanP4_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP4 = N3.frac (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9439a6e939862ba3
  have hBridge2 : q11EdgeS003G024082P08AtanP3 = N3.frac (45486687624053753868875293949341606086164051066875373661364179321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8965ee1bdb34425
  have hBridge3 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge10 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45486687624053753868875293949341606086164051066875373661364179321 : Int) * (3569670285363474692841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08AtanP3 * (q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P08AtanP3 * (q11EdgeS003G024082P08AtanDown ^ 2)) = q11EdgeS003G024082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08AtanDown ^ 2) 3 q11EdgeS003G024082P08AtanP3 q11EdgeS003G024082P08AtanP4 q11EdgeS003G024082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c44941155f78b641 : q11EdgeS003G024082P08AtanP5 = N3.frac (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanP5_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP5 = N3.frac (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c44941155f78b641
  have hBridge2 : q11EdgeS003G024082P08AtanP4 = N3.frac (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9439a6e939862ba3
  have hBridge3 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge10 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162372477191195196240935377452367489418325488814997663798712128276776623112740518940961 : Int) * (3569670285363474692841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08AtanP4 * (q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P08AtanP4 * (q11EdgeS003G024082P08AtanDown ^ 2)) = q11EdgeS003G024082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08AtanDown ^ 2) 4 q11EdgeS003G024082P08AtanP4 q11EdgeS003G024082P08AtanP5 q11EdgeS003G024082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_821415f220313c80 : q11EdgeS003G024082P08AtanP6 = N3.frac (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanP6_exact : (q11EdgeS003G024082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P08AtanP6 = N3.frac (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_821415f220313c80
  have hBridge2 : q11EdgeS003G024082P08AtanP5 = N3.frac (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c44941155f78b641
  have hBridge3 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59746717779 : Int) * (59746717779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3569670285363474692841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P08AtanDown ^ 2) = (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanDown) := pow_two q11EdgeS003G024082P08AtanDown
  have hBridge10 : (q11EdgeS003G024082P08AtanDown ^ 2) = N3.frac (3569670285363474692841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (579616206990268041928912669880323934026678102205577197610275362502087243184976809098500732479685742088360201 : Int) * (3569670285363474692841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P08AtanP5 * (q11EdgeS003G024082P08AtanDown ^ 2)) = N3.frac (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P08AtanP5 * (q11EdgeS003G024082P08AtanDown ^ 2)) = q11EdgeS003G024082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P08AtanDown ^ 2) 5 q11EdgeS003G024082P08AtanP5 q11EdgeS003G024082P08AtanP6 q11EdgeS003G024082P08AtanP5_exact hBridge19
def q11EdgeS003G024082P08AtanSeries : QI := ⟨((133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227 : Rat) / (715 * 2 ^ 520)), ((133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G024082P08AtanShifted : QI := ⟨((70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923 : Rat) / (68187713623046875 * 2 ^ 520)), ((70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G024082P08AtanPositive : QI := ⟨((297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379 : Rat) / (68187713623046875 * 2 ^ 520)), ((297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G024082P08AtanValue : QI := ⟨((349515980429 : Rat) / 274877906944), ((699031960859 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b5937120588d9158 : q11EdgeS003G024082P08AtanSeries.lo = N3.frac (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6034f767c407435 : q11EdgeS003G024082P08AtanSeries.hi = N3.frac (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanSeries_exact : atser q11EdgeS003G024082P08AtanRatio = q11EdgeS003G024082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P08AtanRatio q11EdgeS003G024082P08AtanDown q11EdgeS003G024082P08AtanUp q11EdgeS003G024082P08AtanH0 q11EdgeS003G024082P08AtanP6 q11EdgeS003G024082P08AtanSeries
    q11EdgeS003G024082P08AtanDown_exact q11EdgeS003G024082P08AtanUp_exact q11EdgeS003G024082P08AtanH0_exact q11EdgeS003G024082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P08AtanDown = N3.frac (59746717779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P08AtanUp = N3.frac (14936679445) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G024082P08AtanH0 = N3.frac (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bf8b1f199986989
  have hBridge7 : q11EdgeS003G024082P08AtanP6 = N3.frac (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_821415f220313c80
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59746717779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59746717779 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (59746717779 : Int) * (141884202989117405784664813242801542287253935772763199491014158553701465910159037946588190764711878195135637489304271629011 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (8477115433289145851712990642929405550342495049522275154986699377601160299552861409200956309553454778773792823698714448077676805886569 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanH0) = N3.frac (8477115433289145851712990642929405550342495049522275154986699377601160299552861409200956309553454778773792823698714448077676805886569) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59746717779 : Int) * (2069038751008244936260226793648176895311197192853369455081725948729812479085856563791079619016254407522660541264101154939844021041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) = N3.frac (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) / (13 : Rat)) = N3.frac (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((8477115433289145851712990642929405550342495049522275154986699377601160299552861409200956309553454778773792823698714448077676805886569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanH0) - ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) / (13 : Rat))) = N3.frac (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((8477115433289145851712990642929405550342495049522275154986699377601160299552861409200956309553454778773792823698714448077676805886569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (123618274330304261908845613942631694782026527060027300561986897638981129711535012027300344315082993699921253906125635608298812447417164787939 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (133226648401039745477178063844880002324076202703687727230745554674375389116372973000239399070476439512443059947137459622853259436145829141607210205034940088517 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanH0) + ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) / (13 : Rat))) = N3.frac (133226648401039745477178063844880002324076202703687727230745554674375389116372973000239399070476439512443059947137459622853259436145829141607210205034940088517) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14936679445 : Int) * 1099511627776 - (59746717779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G024082P08AtanUp - q11EdgeS003G024082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((133226648401039745477178063844880002324076202703687727230745554674375389116372973000239399070476439512443059947137459622853259436145829141607210205034940088517 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanH0) + ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P08AtanUp - q11EdgeS003G024082P08AtanDown)) = N3.frac (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082P08AtanSeries.lo = N3.frac (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5937120588d9158
  have hBridge52 : q11EdgeS003G024082P08AtanSeries.hi = N3.frac (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6034f767c407435
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanH0) - ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) / (13 : Rat))) = q11EdgeS003G024082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanH0) + ((q11EdgeS003G024082P08AtanDown * q11EdgeS003G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P08AtanUp - q11EdgeS003G024082P08AtanDown)) = q11EdgeS003G024082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_76b7ce04cce911b5 : q11EdgeS003G024082P08AtanShifted.lo = N3.frac (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15724dd35522b0cf : q11EdgeS003G024082P08AtanShifted.hi = N3.frac (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanShifted_exact : atanS q11EdgeS003G024082P08AtanReduced = q11EdgeS003G024082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P08AtanReduced q11EdgeS003G024082P08AtanRatio q11EdgeS003G024082P08AtanIndex q11EdgeS003G024082P08AtanSeries q11EdgeS003G024082P08AtanShifted
    q11EdgeS003G024082P08AtanIndex_exact q11EdgeS003G024082P08AtanRatio_exact q11EdgeS003G024082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P08AtanSeries.lo = N3.frac (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5937120588d9158
  have hBridge9 : q11EdgeS003G024082P08AtanSeries.hi = N3.frac (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6034f767c407435
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (133226648401039731879167887511411192351058669014201301207827578071372327297814232712315130801625116509405185288008152631515329762325912228737840989146813415227 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P08AtanSeries.lo) = N3.frac (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (133226648403271795690653998290317844343378316612297974902751009047239686342505113793495531488862458376133456706516735878605065171516074444217901329028937564357 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P08AtanSeries.hi) = N3.frac (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P08AtanShifted.lo = N3.frac (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76b7ce04cce911b5
  have hBridge21 : q11EdgeS003G024082P08AtanShifted.hi = N3.frac (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15724dd35522b0cf
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P08AtanSeries.lo) = q11EdgeS003G024082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P08AtanSeries.hi) = q11EdgeS003G024082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_54b00004f6256bf2 : q11EdgeS003G024082P08AtanPositive.lo = N3.frac (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3846326839c5cea1 : q11EdgeS003G024082P08AtanPositive.hi = N3.frac (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P08AtanPositive_exact : atanP q11EdgeS003G024082P08AtanMagnitude = q11EdgeS003G024082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P08AtanMagnitude q11EdgeS003G024082P08AtanReduced q11EdgeS003G024082P08AtanShifted q11EdgeS003G024082P08AtanPositive
    q11EdgeS003G024082P08AtanReduced_exact q11EdgeS003G024082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P08AtanMagnitude = N3.frac (5621368794766160067551) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (5621368794766160067551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3887004169916160067550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P08AtanShifted.lo = N3.frac (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76b7ce04cce911b5
  have hBridge24 : q11EdgeS003G024082P08AtanShifted.hi = N3.frac (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15724dd35522b0cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (70042109417840350421330303712551356748130249780798537892066880855453796961066574647733102307659310828681214106260675699325341796927491290343967675063372854557806558167765941 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P08AtanShifted.hi) = N3.frac (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (70042109417627484227902794299223182353662733199316616710839094103185022698408653576251582221049788395972864729431383091646117565986188892713600151745852565188605810656078923 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P08AtanShifted.lo) = N3.frac (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P08AtanPositive.lo = N3.frac (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54b00004f6256bf2
  have hBridge46 : q11EdgeS003G024082P08AtanPositive.hi = N3.frac (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3846326839c5cea1
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P08AtanShifted.hi) = q11EdgeS003G024082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P08AtanShifted.lo) = q11EdgeS003G024082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P08AtanValue_exact : atanI q11EdgeS003G024082P08AtanArgument = q11EdgeS003G024082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P08AtanArgument q11EdgeS003G024082P08AtanMagnitude q11EdgeS003G024082P08AtanPositive q11EdgeS003G024082P08AtanValue
    q11EdgeS003G024082P08AtanMagnitude_exact q11EdgeS003G024082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P08AtanArgument = N3.frac (5621368794766160067551) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (5621368794766160067551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5621368794766160067551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P08AtanPositive.lo = N3.frac (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54b00004f6256bf2
  have hBridge10 : q11EdgeS003G024082P08AtanPositive.hi = N3.frac (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3846326839c5cea1
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1398063921716 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19785705324750466001030007984156870775310966848299209048073965841159719567845417973624833039421718663435374535704726961779274012081080967365243730924072890046939637538095104 rfl
  have hInt13 : (297598731510104045292526341174200999711067096472089185249009029091730602311706467457165404798688107448885084719102071830995756861163494351038631880152737369941954072501218379 : Int) * 1099511627776 < ((1398063921716 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214261723139823677704913055339016468608178939443779923399981366977713846875088812700528978561880428572853023379415818115379759830949724635947745991716311109953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P08AtanPositive.lo) = N3.frac (1398063921716) 1099511627776 := root129_rdn_cert (1398063921716 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1398063921718 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19787132980827415240464928288179829851469968480449958663215240680407216456672937702393063238509855236550494513449154144980360102304840187895992783576586368465351245134036991 rfl
  have hInt17 : (297598731510316911487124087729852044824064328370186973127154265375459772236604665192741292717512301034964203153937875174856423081680399474054794572685411687327719768626107317 : Int) * 1099511627776 ≤ (1398063921718 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214260295483746728465478135034993509532019937811629173784840092138466349986261292971760748362792291999737903401671390932178673740725965415416996939063797631534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS003G024082P08AtanPositive.hi) = N3.frac (1398063921718) 1099511627776 := root129_rup_cert (1398063921718 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P08AtanValue.lo = N3.frac (349515980429) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G024082P08AtanValue.hi = N3.frac (699031960859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1398063921716 : Int) * 274877906944 = (349515980429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P08AtanPositive.lo) = q11EdgeS003G024082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1398063921718 : Int) * 549755813888 = (699031960859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P08AtanPositive.hi) = q11EdgeS003G024082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P08 : EV := ⟨⟨((-282636626747 : Rat) / 549755813888), ((-565273253473 : Rat) / 1099511627776)⟩, ⟨((307680657777 : Rat) / 2199023255552), ((307680657811 : Rat) / 2199023255552)⟩, ⟨((349515980429 : Rat) / 274877906944), ((699031960859 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G024082P08AtU_exact : edge q11EdgeS003G024082P08U q11EdgeS003G024082Y = q11EdgeS003G024082P08 := by
  refine q11Edge082_exact q11EdgeS003G024082P08U q11EdgeS003G024082Y q11EdgeS003G024082P08LogArgument q11EdgeS003G024082P08AtanArgument q11EdgeS003G024082P08LogValue q11EdgeS003G024082P08AtanValue q11EdgeS003G024082P08
    q11EdgeS003G024082P08LogArgument_exact q11EdgeS003G024082P08AtanArgument_exact q11EdgeS003G024082P08LogValue_exact q11EdgeS003G024082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P08U = N3.frac (5621368794766160067551) (5114720186568947245000) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (5114720186568947245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5114720186568947244999 rfl
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (5621368794766160067551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5621368794766160067551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P08LogValue.lo = N3.frac (307680657777) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082P08LogValue.hi = N3.frac (307680657811) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (307680657777 : Int) * (2199023255552 : Int) = (307680657777 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) = N3.frac (307680657777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (307680657811 : Int) * (2199023255552 : Int) = (307680657811 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) = N3.frac (307680657811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P08AtanValue.lo = N3.frac (349515980429) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G024082P08AtanValue.hi = N3.frac (699031960859) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((307680657777 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1891342597775 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1891342597775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (449895545436255167824369654169600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5621368794766160067551 : Int) * (-1891342597775 : Int) * (449895545436255167824369654169600 : Int) = (-425277370373774000232935112891961 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) - (1 : Rat))) = N3.frac (-425277370373774000232935112891961) (449895545436255167824369654169600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (349515980429 : Int) * (2196755592950464686642429952 : Int) = (947168987930972698532265625 : Int) * 1022944037313789449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.lo) = N3.frac (947168987930972698532265625) (2196755592950464686642429952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (449895545436255167824369654169600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (449895545436255167824369654169600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-425277370373774000232935112891961 : Int) * 2196755592950464686642429952 + (947168987930972698532265625 : Int) * 449895545436255167824369654169600) * (449895545436255167824369654169600 : Int) = (-231297161645510791573527112891961 : Int) * 449895545436255167824369654169600 * 2196755592950464686642429952 := rfl
  have hBridge57 : ((q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.lo)) = N3.frac (-231297161645510791573527112891961) (449895545436255167824369654169600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((307680657811 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1891342597741 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1891342597741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5621368794766160067551 : Int) * (-1891342597741 : Int) * (11247388635906379195609241354240000 : Int) = (-10631934259153223466801328380002291 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10631934259153223466801328380002291) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (699031960859 : Int) * (4393511185900929373284859904 : Int) = (1894337975864655341790859375 : Int) * 1022944037313789449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.hi) = N3.frac (1894337975864655341790859375) (4393511185900929373284859904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10631934259153223466801328380002291 : Int) * 4393511185900929373284859904 + (1894337975864655341790859375 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (-5782429040939705791816728380002291 : Int) * 11247388635906379195609241354240000 * 4393511185900929373284859904 := rfl
  have hBridge77 : ((q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.hi)) = N3.frac (-5782429040939705791816728380002291) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (449895545436255167824369654169600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-565273253494 : Int) * 449895545436255167824369654169600 ≤ (-231297161645510791573527112891961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385497173669359706663660933873664 rfl
  have hInt80 : (-231297161645510791573527112891961 : Int) * 1099511627776 < ((-565273253494 : Int)+1) * 449895545436255167824369654169600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64398371766895461160708720295935 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.lo))) = N3.frac (-565273253494) 1099511627776 := root129_rdn_cert (-565273253494 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-565273253473 : Int)-1) * 11247388635906379195609241354240000 < (-5782429040939705791816728380002291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2463324942236914528976080610525183 rfl
  have hInt84 : (-5782429040939705791816728380002291 : Int) * 1099511627776 ≤ (-565273253473 : Int) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8784063693669464666633160743714816 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.hi))) = N3.frac (-565273253473) 1099511627776 := root129_rup_cert (-565273253473 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P08.g.lo = N3.frac (-282636626747) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-565273253494 : Int) * 549755813888 = (-282636626747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.lo))) = q11EdgeS003G024082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P08.g.hi = N3.frac (-565273253473) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-565273253473 : Int) * 1099511627776 = (-565273253473 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P08AtanValue.hi))) = q11EdgeS003G024082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P08.l.lo = N3.frac (307680657777) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (307680657777 : Int) * 2199023255552 = (307680657777 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.lo) = q11EdgeS003G024082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P08.l.hi = N3.frac (307680657811) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (307680657811 : Int) * 2199023255552 = (307680657811 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P08LogValue.hi) = q11EdgeS003G024082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P08.a.lo = N3.frac (349515980429) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (349515980429 : Int) * 274877906944 = (349515980429 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G024082P08AtanValue.lo = q11EdgeS003G024082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P08.a.hi = N3.frac (699031960859) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (699031960859 : Int) * 549755813888 = (699031960859 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G024082P08AtanValue.hi = q11EdgeS003G024082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P08_exact : edge (q11EdgeS003G024082X - pinnedEdge 8) q11EdgeS003G024082Y = q11EdgeS003G024082P08 := by
  rw [q11EdgeS003G024082P08U_exact]
  exact q11EdgeS003G024082P08AtU_exact

end Li2Lean.P0.Q11Data
end
