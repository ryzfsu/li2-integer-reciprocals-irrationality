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
def q11EdgeS003G024082P02U : Rat := ((9457408934692870501301 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082P02LogArgument : Rat := ((92450604409939616932220841577841099042692601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082P02AtanArgument : Rat := ((9457408934692870501301 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082P02U_exact : q11EdgeS003G024082X - pinnedEdge 2 = q11EdgeS003G024082P02U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (16 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (9457408934692870501301 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 2) = N3.frac (9457408934692870501301) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P02U = N3.frac (9457408934692870501301) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9457408934692870501301 : Int) * 5114720186568947245000 = (9457408934692870501301 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 2) = q11EdgeS003G024082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P02LogArgument_exact : q11EdgeS003G024082P02U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P02LogArgument := by
  have hBridge1 : q11EdgeS003G024082P02U = N3.frac (9457408934692870501301) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9457408934692870501301 : Int) * (9457408934692870501301 : Int) * (26160362586895886513864876107593090025000000 : Int) = (89442583758008535694698341577841099042692601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082P02U * q11EdgeS003G024082P02U) = N3.frac (89442583758008535694698341577841099042692601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02U ^ 2) = (q11EdgeS003G024082P02U * q11EdgeS003G024082P02U) := pow_two q11EdgeS003G024082P02U
  have hBridge8 : (q11EdgeS003G024082P02U ^ 2) = N3.frac (89442583758008535694698341577841099042692601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89442583758008535694698341577841099042692601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (92450604409939616932220841577841099042692601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P02U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (92450604409939616932220841577841099042692601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P02LogArgument = N3.frac (92450604409939616932220841577841099042692601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92450604409939616932220841577841099042692601 : Int) * 26160362586895886513864876107593090025000000 = (92450604409939616932220841577841099042692601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P02U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P02AtanArgument_exact : q11EdgeS003G024082P02U / q11EdgeS003G024082Y = q11EdgeS003G024082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P02U = N3.frac (9457408934692870501301) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9457408934692870501301 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (9457408934692870501301 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P02U / q11EdgeS003G024082Y) = N3.frac (9457408934692870501301) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P02AtanArgument = N3.frac (9457408934692870501301) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9457408934692870501301 : Int) * 1734364624850000000000 = (9457408934692870501301 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P02U / q11EdgeS003G024082Y) = q11EdgeS003G024082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P02LogK : Int := 2
def q11EdgeS003G024082P02LogDown : Rat := ((60713580879 : Rat) / 68719476736)
def q11EdgeS003G024082P02LogUp : Rat := ((971417294065 : Rat) / 1099511627776)
def q11EdgeS003G024082P02LogY : Rat := ((-8005895857 : Rat) / 129433057615)
theorem q11EdgeS003G024082P02LogK_exact : logRed q11EdgeS003G024082P02LogArgument = q11EdgeS003G024082P02LogK := by
  have hBridge1 : q11EdgeS003G024082P02LogArgument = N3.frac (92450604409939616932220841577841099042692601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9422229591874674069012313705963589348932599 : Int) * 92450604409939616932220841577841099042692601 + (33298117247594060749409161359983480439932809 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P02LogArgument.num = (92450604409939616932220841577841099042692601 : Int) ∧ q11EdgeS003G024082P02LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (-9422229591874674069012313705963589348932599) (33298117247594060749409161359983480439932809) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 92450604409939616932220841577841099042692601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92450604409939616932220841577841099042692601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92450604409939616932220841577841099042692601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92450604409939616932220841577841099042692601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (92450604409939616932220841577841099042692601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P02LogArgument / pow2z (2 : Int)) = N3.frac (92450604409939616932220841577841099042692601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (104641450347583546055459504430372360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104641450347583546055459504430372360099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (92450604409939616932220841577841099042692601 : Int) * 3 ≤ (4 : Int) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141213988160515333425175492987966143271922197 rfl
  have hBridge42 : (q11EdgeS003G024082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (104641450347583546055459504430372360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104641450347583546055459504430372360099999999 rfl
  have hInt45 : (2 : Int) * 104641450347583546055459504430372360100000000 ≤ (92450604409939616932220841577841099042692601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68068912534651758685743515872778576928077803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92450604409939616932220841577841099042692601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G024082P02LogDown_exact : rdn (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK) = q11EdgeS003G024082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogArgument = N3.frac (92450604409939616932220841577841099042692601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92450604409939616932220841577841099042692601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (92450604409939616932220841577841099042692601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK) = N3.frac (92450604409939616932220841577841099042692601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104641450347583546055459504430372360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (971417294064 : Int) * 104641450347583546055459504430372360100000000 ≤ (92450604409939616932220841577841099042692601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65731636651836318081949276024376597101285376 rfl
  have hInt18 : (92450604409939616932220841577841099042692601 : Int) * 1099511627776 < ((971417294064 : Int)+1) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38909813695747227973510228405995762998714623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK)) = N3.frac (971417294064) 1099511627776 := root129_rdn_cert (971417294064 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P02LogDown = N3.frac (60713580879) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (971417294064 : Int) * 68719476736 = (60713580879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK)) = q11EdgeS003G024082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P02LogUp_exact : rup (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK) = q11EdgeS003G024082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogArgument = N3.frac (92450604409939616932220841577841099042692601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92450604409939616932220841577841099042692601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (92450604409939616932220841577841099042692601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK) = N3.frac (92450604409939616932220841577841099042692601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104641450347583546055459504430372360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((971417294065 : Int)-1) * 104641450347583546055459504430372360100000000 < (92450604409939616932220841577841099042692601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65731636651836318081949276024376597101285375 rfl
  have hInt18 : (92450604409939616932220841577841099042692601 : Int) * 1099511627776 ≤ (971417294065 : Int) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38909813695747227973510228405995762998714624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK)) = N3.frac (971417294065) 1099511627776 := root129_rup_cert (971417294065 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P02LogUp = N3.frac (971417294065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (971417294065 : Int) * 1099511627776 = (971417294065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P02LogArgument / pow2z q11EdgeS003G024082P02LogK)) = q11EdgeS003G024082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P02LogY_exact : logCoordinate q11EdgeS003G024082P02LogDown = q11EdgeS003G024082P02LogY := by
  have hBridge1 : q11EdgeS003G024082P02LogDown = N3.frac (60713580879) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((60713580879 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-8005895857 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P02LogDown - (1 : Rat)) = N3.frac (-8005895857) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((60713580879 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (129433057615 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P02LogDown + (1 : Rat)) = N3.frac (129433057615) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8005895857 : Int) * 68719476736 * (129433057615 : Int) = (-8005895857 : Int) * 68719476736 * (129433057615 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P02LogDown - (1 : Rat)) / (q11EdgeS003G024082P02LogDown + (1 : Rat))) = N3.frac (-8005895857) (129433057615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P02LogDown = ((q11EdgeS003G024082P02LogDown - (1 : Rat)) / (q11EdgeS003G024082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P02LogDown = N3.frac (-8005895857) (129433057615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt23 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8005895857 : Int) * 129433057615 = (-8005895857 : Int) * 129433057615 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P02LogDown = q11EdgeS003G024082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P02LogH0 : Rat := ((915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012 : Rat) / 914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125)
def q11EdgeS003G024082P02LogH1 : Rat := ((18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463 : Rat) / 54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125)
def q11EdgeS003G024082P02LogH2 : Rat := ((653466353652418284088390866010549337238610999086029178068651626169312 : Rat) / 3258400762974849732190047669254844723740242750207587262986582063703125)
def q11EdgeS003G024082P02LogH3 : Rat := ((27868299508983623461295819812732862804042351663 : Rat) / 194497524161279773968116165049043025119659883125)
def q11EdgeS003G024082P02LogH4 : Rat := ((184858929755505172250516 : Rat) / 1658538723953223039334275)
def q11EdgeS003G024082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P02LogP1 : Rat := ((64094368473129764449 : Rat) / 16752916403567909488225)
def q11EdgeS003G024082P02LogP2 : Rat := ((4108088069969330692546820471566224273601 : Rat) / 280660208024934738770730396896165981413650625)
def q11EdgeS003G024082P02LogP3 : Rat := ((263305310476682771002127229753362324578733971841147259010849 : Rat) / 4701877002849711013261252047986788923146093434642983063472701390625)
def q11EdgeS003G024082P02LogP4 : Rat := ((16876387590624340467873802797765617960022041158975617213068873300156980105507201 : Rat) / 78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625)
def q11EdgeS003G024082P02LogP5 : Rat := ((1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249 : Rat) / 1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625)
def q11EdgeS003G024082P02LogP6 : Rat := ((69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801 : Rat) / 22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625)
theorem q11EdgeS003G024082P02LogH6_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 6 0 = q11EdgeS003G024082P02LogH6 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P02LogH5_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 5 1 = q11EdgeS003G024082P02LogH5 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64094368473129764449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 16752916403567909488225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH6)) = q11EdgeS003G024082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 5 0 q11EdgeS003G024082P02LogH6 q11EdgeS003G024082P02LogH5 q11EdgeS003G024082P02LogH6_exact hBridge32
theorem q11EdgeS003G024082P02LogH4_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 4 2 = q11EdgeS003G024082P02LogH4 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH4 = N3.frac (184858929755505172250516) (1658538723953223039334275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184282080439247004370475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64094368473129764449 : Int) * (1 : Int) * (184282080439247004370475 : Int) = (64094368473129764449 : Int) * 16752916403567909488225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH5) = N3.frac (64094368473129764449) (184282080439247004370475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184282080439247004370475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1658538723953223039334275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184282080439247004370475 + (64094368473129764449 : Int) * 9) * (1658538723953223039334275 : Int) = (184858929755505172250516 : Int) * 9 * 184282080439247004370475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH5)) = N3.frac (184858929755505172250516) (1658538723953223039334275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1658538723953223039334275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1658538723953223039334275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184858929755505172250516 : Int) * 1658538723953223039334275 = (184858929755505172250516 : Int) * 1658538723953223039334275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH5)) = q11EdgeS003G024082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 4 1 q11EdgeS003G024082P02LogH5 q11EdgeS003G024082P02LogH4 q11EdgeS003G024082P02LogH5_exact hBridge32
theorem q11EdgeS003G024082P02LogH3_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 3 3 = q11EdgeS003G024082P02LogH3 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH3 = N3.frac (27868299508983623461295819812732862804042351663) (194497524161279773968116165049043025119659883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P02LogH4 = N3.frac (184858929755505172250516) (1658538723953223039334275) := rfl
  have hInt19 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1658538723953223039334275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27785360594468539138302309292720432159951411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64094368473129764449 : Int) * (184858929755505172250516 : Int) * (27785360594468539138302309292720432159951411875 : Int) = (11848416359297760427644360001775806298705684 : Int) * 16752916403567909488225 * 1658538723953223039334275 := rfl
  have hBridge23 : ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH4) = N3.frac (11848416359297760427644360001775806298705684) (27785360594468539138302309292720432159951411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27785360594468539138302309292720432159951411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194497524161279773968116165049043025119659883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27785360594468539138302309292720432159951411875 + (11848416359297760427644360001775806298705684 : Int) * 7) * (194497524161279773968116165049043025119659883125 : Int) = (27868299508983623461295819812732862804042351663 : Int) * 7 * 27785360594468539138302309292720432159951411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH4)) = N3.frac (27868299508983623461295819812732862804042351663) (194497524161279773968116165049043025119659883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194497524161279773968116165049043025119659883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194497524161279773968116165049043025119659883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27868299508983623461295819812732862804042351663 : Int) * 194497524161279773968116165049043025119659883125 = (27868299508983623461295819812732862804042351663 : Int) * 194497524161279773968116165049043025119659883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH4)) = q11EdgeS003G024082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 3 2 q11EdgeS003G024082P02LogH4 q11EdgeS003G024082P02LogH3 q11EdgeS003G024082P02LogH4_exact hBridge32
theorem q11EdgeS003G024082P02LogH2_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 2 4 = q11EdgeS003G024082P02LogH2 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH2 = N3.frac (653466353652418284088390866010549337238610999086029178068651626169312) (3258400762974849732190047669254844723740242750207587262986582063703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P02LogH3 = N3.frac (27868299508983623461295819812732862804042351663) (194497524161279773968116165049043025119659883125) := rfl
  have hInt19 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194497524161279773968116165049043025119659883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64094368473129764449 : Int) * (27868299508983623461295819812732862804042351663 : Int) * (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) = (1786201057448337650381332159580392490562449044511725471335213428687 : Int) * 16752916403567909488225 * 194497524161279773968116165049043025119659883125 := rfl
  have hBridge23 : ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH3) = N3.frac (1786201057448337650381332159580392490562449044511725471335213428687) (3258400762974849732190047669254844723740242750207587262986582063703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3258400762974849732190047669254844723740242750207587262986582063703125 + (1786201057448337650381332159580392490562449044511725471335213428687 : Int) * 5) * (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) = (653466353652418284088390866010549337238610999086029178068651626169312 : Int) * 5 * 3258400762974849732190047669254844723740242750207587262986582063703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH3)) = N3.frac (653466353652418284088390866010549337238610999086029178068651626169312) (3258400762974849732190047669254844723740242750207587262986582063703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (653466353652418284088390866010549337238610999086029178068651626169312 : Int) * 3258400762974849732190047669254844723740242750207587262986582063703125 = (653466353652418284088390866010549337238610999086029178068651626169312 : Int) * 3258400762974849732190047669254844723740242750207587262986582063703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH3)) = q11EdgeS003G024082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 2 3 q11EdgeS003G024082P02LogH3 q11EdgeS003G024082P02LogH2 q11EdgeS003G024082P02LogH3_exact hBridge32
theorem q11EdgeS003G024082P02LogH1_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 1 5 = q11EdgeS003G024082P02LogH1 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH1 = N3.frac (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463) (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P02LogH2 = N3.frac (653466353652418284088390866010549337238610999086029178068651626169312) (3258400762974849732190047669254844723740242750207587262986582063703125) := rfl
  have hInt19 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3258400762974849732190047669254844723740242750207587262986582063703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64094368473129764449 : Int) * (653466353652418284088390866010549337238610999086029178068651626169312 : Int) * (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) = (41883513255790623569205462263879976234141965461064703903383225897856534275343390752389088 : Int) * 16752916403567909488225 * 3258400762974849732190047669254844723740242750207587262986582063703125 := rfl
  have hBridge23 : ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH2) = N3.frac (41883513255790623569205462263879976234141965461064703903383225897856534275343390752389088) (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 + (41883513255790623569205462263879976234141965461064703903383225897856534275343390752389088 : Int) * 3) * (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) = (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463 : Int) * 3 * 54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH2)) = N3.frac (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463) (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463 : Int) * 54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 = (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463 : Int) * 54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH2)) = q11EdgeS003G024082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 1 4 q11EdgeS003G024082P02LogH2 q11EdgeS003G024082P02LogH1 q11EdgeS003G024082P02LogH2_exact hBridge32
theorem q11EdgeS003G024082P02LogH0_exact : hsum (q11EdgeS003G024082P02LogY ^ 2) 0 6 = q11EdgeS003G024082P02LogH0 := by
  have hBridge1 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt2 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge6 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge8 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P02LogH0 = N3.frac (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012) (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P02LogH1 = N3.frac (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463) (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125) := rfl
  have hInt19 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (64094368473129764449 : Int) * (18237788710402307911769139846119125056184405037232959064319864165548660547508337079780123463 : Int) * (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) = (1168939549739611627969518198661924783450785676943964425970692040377605544076794545549551488743018718761328166887 : Int) * 16752916403567909488225 * 54587715591439551864599803151565735239850789215315683081249442818952412039698981067083203125 := rfl
  have hBridge23 : ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH1) = N3.frac (1168939549739611627969518198661924783450785676943964425970692040377605544076794545549551488743018718761328166887) (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 + (1168939549739611627969518198661924783450785676943964425970692040377605544076794545549551488743018718761328166887 : Int) * 1) * (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) = (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012 : Int) * 1 * 914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH1)) = N3.frac (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012) (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012 : Int) * 914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 = (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012 : Int) * 914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P02LogY ^ 2) * q11EdgeS003G024082P02LogH1)) = q11EdgeS003G024082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 0 5 q11EdgeS003G024082P02LogH1 q11EdgeS003G024082P02LogH0 q11EdgeS003G024082P02LogH1_exact hBridge32
theorem q11EdgeS003G024082P02LogP0_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P02LogP0 := by
  have hBridge1 : q11EdgeS003G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P02LogP1_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P02LogP1 := by
  have hBridge1 : q11EdgeS003G024082P02LogP1 = N3.frac (64094368473129764449) (16752916403567909488225) := rfl
  have hBridge2 : q11EdgeS003G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt4 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge8 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge10 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (64094368473129764449 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 1 * 16752916403567909488225 := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogP0 * (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64094368473129764449 : Int) * 16752916403567909488225 = (64094368473129764449 : Int) * 16752916403567909488225 := rfl
  have hBridge19 : (q11EdgeS003G024082P02LogP0 * (q11EdgeS003G024082P02LogY ^ 2)) = q11EdgeS003G024082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 0 q11EdgeS003G024082P02LogP0 q11EdgeS003G024082P02LogP1 q11EdgeS003G024082P02LogP0_exact hBridge19
theorem q11EdgeS003G024082P02LogP2_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P02LogP2 := by
  have hBridge1 : q11EdgeS003G024082P02LogP2 = N3.frac (4108088069969330692546820471566224273601) (280660208024934738770730396896165981413650625) := rfl
  have hBridge2 : q11EdgeS003G024082P02LogP1 = N3.frac (64094368473129764449) (16752916403567909488225) := rfl
  have hBridge3 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt4 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge8 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge10 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge9.trans hBridge8
  have hInt11 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280660208024934738770730396896165981413650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64094368473129764449 : Int) * (64094368473129764449 : Int) * (280660208024934738770730396896165981413650625 : Int) = (4108088069969330692546820471566224273601 : Int) * 16752916403567909488225 * 16752916403567909488225 := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogP1 * (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (4108088069969330692546820471566224273601) (280660208024934738770730396896165981413650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280660208024934738770730396896165981413650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280660208024934738770730396896165981413650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4108088069969330692546820471566224273601 : Int) * 280660208024934738770730396896165981413650625 = (4108088069969330692546820471566224273601 : Int) * 280660208024934738770730396896165981413650625 := rfl
  have hBridge19 : (q11EdgeS003G024082P02LogP1 * (q11EdgeS003G024082P02LogY ^ 2)) = q11EdgeS003G024082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 1 q11EdgeS003G024082P02LogP1 q11EdgeS003G024082P02LogP2 q11EdgeS003G024082P02LogP1_exact hBridge19
theorem q11EdgeS003G024082P02LogP3_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P02LogP3 := by
  have hBridge1 : q11EdgeS003G024082P02LogP3 = N3.frac (263305310476682771002127229753362324578733971841147259010849) (4701877002849711013261252047986788923146093434642983063472701390625) := rfl
  have hBridge2 : q11EdgeS003G024082P02LogP2 = N3.frac (4108088069969330692546820471566224273601) (280660208024934738770730396896165981413650625) := rfl
  have hBridge3 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt4 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge8 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge10 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge9.trans hBridge8
  have hInt11 : (280660208024934738770730396896165981413650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4701877002849711013261252047986788923146093434642983063472701390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4108088069969330692546820471566224273601 : Int) * (64094368473129764449 : Int) * (4701877002849711013261252047986788923146093434642983063472701390625 : Int) = (263305310476682771002127229753362324578733971841147259010849 : Int) * 280660208024934738770730396896165981413650625 * 16752916403567909488225 := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogP2 * (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (263305310476682771002127229753362324578733971841147259010849) (4701877002849711013261252047986788923146093434642983063472701390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4701877002849711013261252047986788923146093434642983063472701390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4701877002849711013261252047986788923146093434642983063472701390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263305310476682771002127229753362324578733971841147259010849 : Int) * 4701877002849711013261252047986788923146093434642983063472701390625 = (263305310476682771002127229753362324578733971841147259010849 : Int) * 4701877002849711013261252047986788923146093434642983063472701390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P02LogP2 * (q11EdgeS003G024082P02LogY ^ 2)) = q11EdgeS003G024082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 2 q11EdgeS003G024082P02LogP2 q11EdgeS003G024082P02LogP3 q11EdgeS003G024082P02LogP2_exact hBridge19
theorem q11EdgeS003G024082P02LogP4_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P02LogP4 := by
  have hBridge1 : q11EdgeS003G024082P02LogP4 = N3.frac (16876387590624340467873802797765617960022041158975617213068873300156980105507201) (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625) := rfl
  have hBridge2 : q11EdgeS003G024082P02LogP3 = N3.frac (263305310476682771002127229753362324578733971841147259010849) (4701877002849711013261252047986788923146093434642983063472701390625) := rfl
  have hBridge3 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt4 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge8 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge10 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge9.trans hBridge8
  have hInt11 : (4701877002849711013261252047986788923146093434642983063472701390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263305310476682771002127229753362324578733971841147259010849 : Int) * (64094368473129764449 : Int) * (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 : Int) = (16876387590624340467873802797765617960022041158975617213068873300156980105507201 : Int) * 4701877002849711013261252047986788923146093434642983063472701390625 * 16752916403567909488225 := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogP3 * (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (16876387590624340467873802797765617960022041158975617213068873300156980105507201) (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16876387590624340467873802797765617960022041158975617213068873300156980105507201 : Int) * 78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 = (16876387590624340467873802797765617960022041158975617213068873300156980105507201 : Int) * 78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P02LogP3 * (q11EdgeS003G024082P02LogY ^ 2)) = q11EdgeS003G024082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 3 q11EdgeS003G024082P02LogP3 q11EdgeS003G024082P02LogP4 q11EdgeS003G024082P02LogP3_exact hBridge19
theorem q11EdgeS003G024082P02LogP5_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P02LogP5 := by
  have hBridge1 : q11EdgeS003G024082P02LogP5 = N3.frac (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249) (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625) := rfl
  have hBridge2 : q11EdgeS003G024082P02LogP4 = N3.frac (16876387590624340467873802797765617960022041158975617213068873300156980105507201) (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625) := rfl
  have hBridge3 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt4 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge8 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge10 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge9.trans hBridge8
  have hInt11 : (78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16876387590624340467873802797765617960022041158975617213068873300156980105507201 : Int) * (64094368473129764449 : Int) * (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 : Int) = (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249 : Int) * 78770152368599641940259456207165563116667805505506036192279138266886597459883089562890625 * 16752916403567909488225 := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogP4 * (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249) (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249 : Int) * 1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 = (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249 : Int) * 1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P02LogP4 * (q11EdgeS003G024082P02LogY ^ 2)) = q11EdgeS003G024082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 4 q11EdgeS003G024082P02LogP4 q11EdgeS003G024082P02LogP5 q11EdgeS003G024082P02LogP4_exact hBridge19
theorem q11EdgeS003G024082P02LogP6_exact : (q11EdgeS003G024082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P02LogP6 := by
  have hBridge1 : q11EdgeS003G024082P02LogP6 = N3.frac (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801) (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625) := rfl
  have hBridge2 : q11EdgeS003G024082P02LogP5 = N3.frac (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249) (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625) := rfl
  have hBridge3 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hInt4 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge8 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge10 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge9.trans hBridge8
  have hInt11 : (1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1081681404728831113207316540490529864841786003090681945075887508799301809568154639585769176803297249 : Int) * (64094368473129764449 : Int) * (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 : Int) = (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801 : Int) * 1319629777727456560519956084183095122272284076082636529933110607859635043436025126628022242019414928795400390625 * 16752916403567909488225 := rfl
  have hBridge15 : (q11EdgeS003G024082P02LogP5 * (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801) (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801 : Int) * 22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 = (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801 : Int) * 22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P02LogP5 * (q11EdgeS003G024082P02LogY ^ 2)) = q11EdgeS003G024082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02LogY ^ 2) 5 q11EdgeS003G024082P02LogP5 q11EdgeS003G024082P02LogP6 q11EdgeS003G024082P02LogP5_exact hBridge19
def q11EdgeS003G024082P02LogPositive : QI := ⟨((347013871053 : Rat) / 274877906944), ((694027742107 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082P02LogPositive_exact : logPos q11EdgeS003G024082P02LogArgument q11EdgeS003G024082P02LogK = q11EdgeS003G024082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P02LogArgument q11EdgeS003G024082P02LogK q11EdgeS003G024082P02LogDown q11EdgeS003G024082P02LogUp q11EdgeS003G024082P02LogY q11EdgeS003G024082P02LogH0 q11EdgeS003G024082P02LogP6 q11EdgeS003G024082P02LogPositive
    q11EdgeS003G024082P02LogDown_exact q11EdgeS003G024082P02LogUp_exact q11EdgeS003G024082P02LogY_exact q11EdgeS003G024082P02LogH0_exact q11EdgeS003G024082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P02LogDown = N3.frac (60713580879) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G024082P02LogUp = N3.frac (971417294065) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P02LogY = N3.frac (-8005895857) (129433057615) := rfl
  have hBridge7 : q11EdgeS003G024082P02LogH0 = N3.frac (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012) (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125) := rfl
  have hBridge8 : q11EdgeS003G024082P02LogP6 = N3.frac (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801) (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (60713580879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60713580878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (129433057615 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129433057614 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8005895857 : Int) * 1 < (0 : Int) * 129433057615 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8005895856 rfl
  have hBridge16 : q11EdgeS003G024082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082P02LogY) = N3.frac (8005895857) (129433057615) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8005895857) (129433057615))
  have hInt18 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8005895857 : Int) * (915672375514867008068299084537546844518143650402211079669616343287104690645242207298768965208197564373973798870012 : Int) * (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) = (-7330777677503822021799981213936039043471229412085918066366478411501721204362011244174749619760486023059087634999980352340284 : Int) * 129433057615 * 914503435965127396440329566338884919734692864725267115243645651246727085101165412753219413719454545655212470703125 := rfl
  have hBridge22 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0) = N3.frac (-7330777677503822021799981213936039043471229412085918066366478411501721204362011244174749619760486023059087634999980352340284) (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7330777677503822021799981213936039043471229412085918066366478411501721204362011244174749619760486023059087634999980352340284 : Int) * (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) = (-14661555355007644043599962427872078086942458824171836132732956823003442408724022488349499239520972046118175269999960704680568 : Int) * 1 * 118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) = N3.frac (-14661555355007644043599962427872078086942458824171836132732956823003442408724022488349499239520972046118175269999960704680568) (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2861460393175201042848412121431603604734819371556186674505732809331607614297284410071859533883308383334954787560914546804641063567818460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8005895857 : Int) * (69329686525222309807974705949567049377825659727137324253409256576117500793362304527158116219909059044222294225899700801 : Int) * (2861460393175201042848412121431603604734819371556186674505732809331607614297284410071859533883308383334954787560914546804641063567818460693359375 : Int) = (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * 129433057615 * 22107647349926981347920404850366430128892535098566648154553316269747983379564886825159774572967453136488703257780290573448808837890625 := rfl
  have hBridge32 : ((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) = N3.frac (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457) (2861460393175201042848412121431603604734819371556186674505732809331607614297284410071859533883308383334954787560914546804641063567818460693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (129433057615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8005895857 : Int) * (-8005895857 : Int) * (16752916403567909488225 : Int) = (64094368473129764449 : Int) * 129433057615 * 129433057615 := rfl
  have hBridge37 : (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) = N3.frac (64094368473129764449) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082P02LogY ^ 2) = (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogY) := pow_two q11EdgeS003G024082P02LogY
  have hBridge39 : (q11EdgeS003G024082P02LogY ^ 2) = N3.frac (64094368473129764449) (16752916403567909488225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 16752916403567909488225 - (64094368473129764449 : Int) * 1) * (16752916403567909488225 : Int) = (16688822035094779723776 : Int) * 1 * 16752916403567909488225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2)) = N3.frac (16688822035094779723776) (16752916403567909488225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2861460393175201042848412121431603604734819371556186674505732809331607614297284410071859533883308383334954787560914546804641063567818460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16752916403567909488225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2850512836797949723451500273814663039961141311711950885069354482393596604323003982446372938721596716744261369212765179194844551472742400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16688822035094779723776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * 16752916403567909488225 * (2850512836797949723451500273814663039961141311711950885069354482393596604323003982446372938721596716744261369212765179194844551472742400000000000 : Int) = (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * 2861460393175201042848412121431603604734819371556186674505732809331607614297284410071859533883308383334954787560914546804641063567818460693359375 * (16688822035094779723776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))) = N3.frac (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457) (2850512836797949723451500273814663039961141311711950885069354482393596604323003982446372938721596716744261369212765179194844551472742400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2850512836797949723451500273814663039961141311711950885069354482393596604323003982446372938721596716744261369212765179194844551472742400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * (1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 : Int) = (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * 1 * 2850512836797949723451500273814663039961141311711950885069354482393596604323003982446372938721596716744261369212765179194844551472742400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2)))) = N3.frac (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457) (1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G024082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G024082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((971417294065 : Int) * 68719476736 - (60713580879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G024082P02LogUp - q11EdgeS003G024082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (971417294064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (60713580879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (971417294064 : Int) = (1 : Int) * 1099511627776 * (60713580879 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082P02LogUp - q11EdgeS003G024082P02LogDown) / q11EdgeS003G024082P02LogDown) = N3.frac (1) (971417294064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1045188040159248231932216767065376447985751814294381991192096643544318754918434793563670077531252129472895835378013899038109668873338880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14661555355007644043599962427872078086942458824171836132732956823003442408724022488349499239520972046118175269999960704680568 : Int) * 1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 - (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * 118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875) * (1045188040159248231932216767065376447985751814294381991192096643544318754918434793563670077531252129472895835378013899038109668873338880000000000 : Int) = (-129462480464240320089441469460996232607672403691715099015591305599350708430600759852750169133252688664121665132670269443675709936048508229265653 : Int) * 118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 * 1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) = N3.frac (-129462480464240320089441469460996232607672403691715099015591305599350708430600759852750169133252688664121665132670269443675709936048508229265653) (1045188040159248231932216767065376447985751814294381991192096643544318754918434793563670077531252129472895835378013899038109668873338880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1045188040159248231932216767065376447985751814294381991192096643544318754918434793563670077531252129472895835378013899038109668873338880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51034572273400792574815271829364084374304287807342870663676593923062439205001698904476078004455670384418741961817084913970198675456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-129462480464240320089441469460996232607672403691715099015591305599350708430600759852750169133252688664121665132670269443675709936048508229265653 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1045188040159248231932216767065376447985751814294381991192096643544318754918434793563670077531252129472895835378013899038109668873338880000000000) * (51034572273400792574815271829364084374304287807342870663676593923062439205001698904476078004455670384418741961817084913970198675456000000000000000000000 : Int) = (64427529585863051111816341962205052896586130727260080428928498197596242141788530080219154414442401634220034695783226274705592031063016108768235004247679 : Int) * 1045188040159248231932216767065376447985751814294381991192096643544318754918434793563670077531252129472895835378013899038109668873338880000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogK : Rat) * L2.lo)) = N3.frac (64427529585863051111816341962205052896586130727260080428928498197596242141788530080219154414442401634220034695783226274705592031063016108768235004247679) (51034572273400792574815271829364084374304287807342870663676593923062439205001698904476078004455670384418741961817084913970198675456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14661555355007644043599962427872078086942458824171836132732956823003442408724022488349499239520972046118175269999960704680568 : Int) * 1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 + (555046250119386016095635163922432091557648876877780454710434785348189104746773486913947506628894436718907645130165436740265481457 : Int) * 118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875) * (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 : Int) = (-1941937206963592590324119415422589385141479761869712216958578272820256996893733737630948107982078223116679141312446225686942785401119337598392741 : Int) * 118366975916389797434276122669528856430875152074314899673595632340461823386080150972532704152686681654164763645584077685546875 * 1425256418398974861725750136907331519980570655855975442534677241196798302161501991223186469360798358372130684606382589597422275736371200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) = N3.frac (-1941937206963592590324119415422589385141479761869712216958578272820256996893733737630948107982078223116679141312446225686942785401119337598392741) (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (971417294064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1941937206963592590324119415422589385141479761869712216958578272820256996893733737630948107982078223116679141312446225686942785401119337598392741 : Int) * 971417294064 + (1 : Int) * 15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000) * (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 : Int) = (-1941937206947453469991188818268040792878009582374509421313555763115380351953075849726829307027736300620608262320719214828106171163730537598392741 : Int) * 15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 * 971417294064 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogUp - q11EdgeS003G024082P02LogDown) / q11EdgeS003G024082P02LogDown)) = N3.frac (-1941937206947453469991188818268040792878009582374509421313555763115380351953075849726829307027736300620608262320719214828106171163730537598392741) (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (153103716820202377724445815488092253122912863422028611991029781769187317615005096713428234013367011153256225885451254741910596026368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1941937206947453469991188818268040792878009582374509421313555763115380351953075849726829307027736300620608262320719214828106171163730537598392741 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000) * (153103716820202377724445815488092253122912863422028611991029781769187317615005096713428234013367011153256225885451254741910596026368000000000000000000000 : Int) = (193282588757746881180974307769932347588147483744408936182878134976614036330069676640762470983743289601372280034569135764655998289852500502200557982139523 : Int) * 15677820602388723478983251505980646719786277214415729867881449653164781323776521903455051162968781942093437530670208485571645033100083200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogUp - q11EdgeS003G024082P02LogDown) / q11EdgeS003G024082P02LogDown)) + ((q11EdgeS003G024082P02LogK : Rat) * L2.hi)) = N3.frac (193282588757746881180974307769932347588147483744408936182878134976614036330069676640762470983743289601372280034569135764655998289852500502200557982139523) (153103716820202377724445815488092253122912863422028611991029781769187317615005096713428234013367011153256225885451254741910596026368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51034572273400792574815271829364084374304287807342870663676593923062439205001698904476078004455670384418741961817084913970198675456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1388055484212 : Int) * 51034572273400792574815271829364084374304287807342870663676593923062439205001698904476078004455670384418741961817084913970198675456000000000000000000000 ≤ (64427529585863051111816341962205052896586130727260080428928498197596242141788530080219154414442401634220034695783226274705592031063016108768235004247679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31035700387286363261564404400639126266145620740148954706795563130109795332929940392462895302607838533915468903253543445951677483199535842867811559931904 rfl
  have hInt115 : (64427529585863051111816341962205052896586130727260080428928498197596242141788530080219154414442401634220034695783226274705592031063016108768235004247679 : Int) * 1099511627776 < ((1388055484212 : Int)+1) * 51034572273400792574815271829364084374304287807342870663676593923062439205001698904476078004455670384418741961817084913970198675456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19998871886114429313250867428724958108158667067193915956881030792952643872071758512013182701847831850503273058563541468018521192256464157132188440068095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogK : Rat) * L2.lo))) = N3.frac (1388055484212) 1099511627776 := root129_rdn_cert (1388055484212 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (153103716820202377724445815488092253122912863422028611991029781769187317615005096713428234013367011153256225885451254741910596026368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1388055484214 : Int)-1) * 153103716820202377724445815488092253122912863422028611991029781769187317615005096713428234013367011153256225885451254741910596026368000000000000000000000 < (193282588757746881180974307769932347588147483744408936182878134976614036330069676640762470983743289601372280034569135764655998289852500502200557982139523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113426984520760873347572661902091453903307773487700462642916822569987545762185802457929402508167611086669942615330416222327134390008976957696868874190847 rfl
  have hInt119 : (193282588757746881180974307769932347588147483744408936182878134976614036330069676640762470983743289601372280034569135764655998289852500502200557982139523 : Int) * 1099511627776 ≤ (1388055484214 : Int) * 153103716820202377724445815488092253122912863422028611991029781769187317615005096713428234013367011153256225885451254741910596026368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39676732299441504376873153586000799219605089934328149348112959199199771852819294255498831505199400066586283270120838519583461636359023042303131125809152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogUp - q11EdgeS003G024082P02LogDown) / q11EdgeS003G024082P02LogDown)) + ((q11EdgeS003G024082P02LogK : Rat) * L2.hi))) = N3.frac (1388055484214) 1099511627776 := root129_rup_cert (1388055484214 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082P02LogPositive.lo = N3.frac (347013871053) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G024082P02LogPositive.hi = N3.frac (694027742107) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1388055484212 : Int) * 274877906944 = (347013871053 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogK : Rat) * L2.lo))) = q11EdgeS003G024082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1388055484214 : Int) * 549755813888 = (694027742107 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082P02LogY * q11EdgeS003G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P02LogY) * q11EdgeS003G024082P02LogP6) / ((1 : Rat) - (q11EdgeS003G024082P02LogY ^ 2))))) + ((q11EdgeS003G024082P02LogUp - q11EdgeS003G024082P02LogDown) / q11EdgeS003G024082P02LogDown)) + ((q11EdgeS003G024082P02LogK : Rat) * L2.hi))) = q11EdgeS003G024082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082P02LogValue : QI := ⟨((347013871053 : Rat) / 274877906944), ((694027742107 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082P02LogValue_exact : logI q11EdgeS003G024082P02LogArgument = q11EdgeS003G024082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P02LogArgument q11EdgeS003G024082P02LogK q11EdgeS003G024082P02LogPositive q11EdgeS003G024082P02LogValue q11EdgeS003G024082P02LogK_exact q11EdgeS003G024082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P02LogArgument = N3.frac (92450604409939616932220841577841099042692601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (92450604409939616932220841577841099042692601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92450604409939616932220841577841099042692600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P02LogPositive.lo = N3.frac (347013871053) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G024082P02LogPositive.hi = N3.frac (694027742107) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G024082P02LogValue.lo = N3.frac (347013871053) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G024082P02LogValue.hi = N3.frac (694027742107) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (347013871053 : Int) * 274877906944 = (347013871053 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G024082P02LogPositive.lo = q11EdgeS003G024082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (694027742107 : Int) * 549755813888 = (694027742107 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G024082P02LogPositive.hi = q11EdgeS003G024082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P02AtanMagnitude : Rat := ((9457408934692870501301 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082P02AtanReduced : Rat := ((1734364624850000000000 : Rat) / 9457408934692870501301)
def q11EdgeS003G024082P02AtanRatio : Rat := ((-148232378546639441253 : Rat) / 2327294139036557765012)
def q11EdgeS003G024082P02AtanDown : Rat := ((-70031209675 : Rat) / 1099511627776)
def q11EdgeS003G024082P02AtanUp : Rat := ((-35015604837 : Rat) / 549755813888)
def q11EdgeS003G024082P02AtanIndex : Nat := 1
theorem q11EdgeS003G024082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P02AtanArgument = q11EdgeS003G024082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P02AtanArgument = N3.frac (9457408934692870501301) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (9457408934692870501301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9457408934692870501301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P02AtanMagnitude = N3.frac (9457408934692870501301) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9457408934692870501301 : Int) * 1734364624850000000000 = (9457408934692870501301 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P02AtanArgument = q11EdgeS003G024082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P02AtanMagnitude = q11EdgeS003G024082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P02AtanMagnitude = N3.frac (9457408934692870501301) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (9457408934692870501301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7723044309842870501300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (9457408934692870501301 : Int) = (1734364624850000000000 : Int) * 1 * (9457408934692870501301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P02AtanMagnitude) = N3.frac (1734364624850000000000) (9457408934692870501301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P02AtanReduced = N3.frac (1734364624850000000000) (9457408934692870501301) := rfl
  have hInt14 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 9457408934692870501301 = (1734364624850000000000 : Int) * 9457408934692870501301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P02AtanMagnitude) = q11EdgeS003G024082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P02AtanIndex_exact : atIdx q11EdgeS003G024082P02AtanReduced = q11EdgeS003G024082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P02AtanReduced = N3.frac (1734364624850000000000) (9457408934692870501301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9457408934692870501301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9457408934692870501300 rfl
  have hInt12 : (1 : Int) * 9457408934692870501301 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4417508064107129498699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9457408934692870501301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9457408934692870501300 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1734364624850000000000 : Int) * 8 < (3 : Int) * 9457408934692870501301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14497309805278611503902 rfl
  have hBridge25 : q11EdgeS003G024082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P02AtanIndex]
theorem q11EdgeS003G024082P02AtanRatio_exact : (q11EdgeS003G024082P02AtanReduced - (q11EdgeS003G024082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P02AtanReduced * ((q11EdgeS003G024082P02AtanIndex : Rat) / 4)) = q11EdgeS003G024082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P02AtanReduced = N3.frac (1734364624850000000000) (9457408934692870501301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37829635738771482005204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (1 : Int) * 9457408934692870501301) * (37829635738771482005204 : Int) = (-2519950435292870501301 : Int) * 9457408934692870501301 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P02AtanReduced - ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2519950435292870501301) (37829635738771482005204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (1 : Int) * (9457408934692870501301 : Int) = (433591156212500000000 : Int) * 9457408934692870501301 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P02AtanReduced * ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (433591156212500000000) (9457408934692870501301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9457408934692870501301 + (433591156212500000000 : Int) * 1) * (9457408934692870501301 : Int) = (9891000090905370501301 : Int) * 1 * 9457408934692870501301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P02AtanReduced * ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9891000090905370501301) (9457408934692870501301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37829635738771482005204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9457408934692870501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2327294139036557765012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9891000090905370501301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2519950435292870501301 : Int) * 9457408934692870501301 * (2327294139036557765012 : Int) = (-148232378546639441253 : Int) * 37829635738771482005204 * (9891000090905370501301 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P02AtanReduced - ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P02AtanReduced * ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-148232378546639441253) (2327294139036557765012) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P02AtanRatio = N3.frac (-148232378546639441253) (2327294139036557765012) := rfl
  have hInt35 : (2327294139036557765012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2327294139036557765012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-148232378546639441253 : Int) * 2327294139036557765012 = (-148232378546639441253 : Int) * 2327294139036557765012 := rfl
  have hBridge38 : ((q11EdgeS003G024082P02AtanReduced - ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P02AtanReduced * ((q11EdgeS003G024082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P02AtanDown_exact : rdn q11EdgeS003G024082P02AtanRatio = q11EdgeS003G024082P02AtanDown := by
  have hBridge1 : q11EdgeS003G024082P02AtanRatio = N3.frac (-148232378546639441253) (2327294139036557765012) := rfl
  have hInt2 : 0 < (2327294139036557765012 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-70031209675 : Int) * 2327294139036557765012 ≤ (-148232378546639441253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344026145155595847772 rfl
  have hInt4 : (-148232378546639441253 : Int) * 1099511627776 < ((-70031209675 : Int)+1) * 2327294139036557765012 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983267993880961917239 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P02AtanRatio) = N3.frac (-70031209675) 1099511627776 := root129_rdn_cert (-70031209675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70031209675 : Int) * 1099511627776 = (-70031209675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P02AtanRatio) = q11EdgeS003G024082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P02AtanUp_exact : rup q11EdgeS003G024082P02AtanRatio = q11EdgeS003G024082P02AtanUp := by
  have hBridge1 : q11EdgeS003G024082P02AtanRatio = N3.frac (-148232378546639441253) (2327294139036557765012) := rfl
  have hInt2 : 0 < (2327294139036557765012 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-70031209674 : Int)-1) * 2327294139036557765012 < (-148232378546639441253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344026145155595847771 rfl
  have hInt4 : (-148232378546639441253 : Int) * 1099511627776 ≤ (-70031209674 : Int) * 2327294139036557765012 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983267993880961917240 rfl
  have hBridge5 : (rup q11EdgeS003G024082P02AtanRatio) = N3.frac (-70031209674) 1099511627776 := root129_rup_cert (-70031209674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P02AtanUp = N3.frac (-35015604837) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70031209674 : Int) * 549755813888 = (-35015604837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P02AtanRatio) = q11EdgeS003G024082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P02AtanH0 : Rat := ((255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599 : Rat) / (99 * 2 ^ 400))
def q11EdgeS003G024082P02AtanH1 : Rat := ((70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633 : Rat) / (99 * 2 ^ 320))
def q11EdgeS003G024082P02AtanH2 : Rat := ((174412591414078250992414553546803884119155667594030398572230137565181754699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G024082P02AtanH3 : Rat := ((144233642891430623114120002863054280811528595433999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G024082P02AtanH4 : Rat := ((13254044682804026599317311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P02AtanP1 : Rat := ((4904370328543813605625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082P02AtanP2 : Rat := ((24052848319500954207075621027662863031640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082P02AtanP3 : Rat := ((117964075615125409751047479328220418997995815821522006740478515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082P02AtanP4 : Rat := ((578539512280919876876360613399790259331545369453273827907584132513559550219879150390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082P02AtanP5 : Rat := ((2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082P02AtanP6 : Rat := ((13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082P02AtanH6_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 6 0 = q11EdgeS003G024082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P02AtanH5_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 5 1 = q11EdgeS003G024082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4904370328543813605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH6)) = q11EdgeS003G024082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P02AtanDown ^ 2) 5 0 q11EdgeS003G024082P02AtanH6 q11EdgeS003G024082P02AtanH5 q11EdgeS003G024082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_44605374a4a56d35 : q11EdgeS003G024082P02AtanH4 = N3.frac (13254044682804026599317311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanH4_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 4 2 = q11EdgeS003G024082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH4 = N3.frac (13254044682804026599317311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44605374a4a56d35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4904370328543813605625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4904370328543813605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH5) = N3.frac (-4904370328543813605625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4904370328543813605625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254044682804026599317311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH5)) = N3.frac (13254044682804026599317311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254044682804026599317311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254044682804026599317311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH5)) = q11EdgeS003G024082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P02AtanDown ^ 2) 4 1 q11EdgeS003G024082P02AtanH5 q11EdgeS003G024082P02AtanH4 q11EdgeS003G024082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f5a330876fe578d : q11EdgeS003G024082P02AtanH3 = N3.frac (144233642891430623114120002863054280811528595433999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanH3_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 3 3 = q11EdgeS003G024082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH3 = N3.frac (144233642891430623114120002863054280811528595433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f5a330876fe578d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P02AtanH4 = N3.frac (13254044682804026599317311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44605374a4a56d35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4904370328543813605625 : Int) * (13254044682804026599317311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65002743475537969720685082265391162058389474375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH4) = N3.frac (-65002743475537969720685082265391162058389474375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65002743475537969720685082265391162058389474375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144233642891430623114120002863054280811528595433999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH4)) = N3.frac (144233642891430623114120002863054280811528595433999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144233642891430623114120002863054280811528595433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144233642891430623114120002863054280811528595433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH4)) = q11EdgeS003G024082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P02AtanDown ^ 2) 3 2 q11EdgeS003G024082P02AtanH4 q11EdgeS003G024082P02AtanH3 q11EdgeS003G024082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ccc15dc2d876355c : q11EdgeS003G024082P02AtanH2 = N3.frac (174412591414078250992414553546803884119155667594030398572230137565181754699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanH2_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 2 4 = q11EdgeS003G024082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH2 = N3.frac (174412591414078250992414553546803884119155667594030398572230137565181754699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ccc15dc2d876355c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P02AtanH3 = N3.frac (144233642891430623114120002863054280811528595433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f5a330876fe578d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4904370328543813605625 : Int) * (144233642891430623114120002863054280811528595433999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-101053599796359527266379805349009789553047639331175656361775272557520625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH3) = N3.frac (-101053599796359527266379805349009789553047639331175656361775272557520625) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-101053599796359527266379805349009789553047639331175656361775272557520625 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174412591414078250992414553546803884119155667594030398572230137565181754699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH3)) = N3.frac (174412591414078250992414553546803884119155667594030398572230137565181754699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174412591414078250992414553546803884119155667594030398572230137565181754699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174412591414078250992414553546803884119155667594030398572230137565181754699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH3)) = q11EdgeS003G024082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P02AtanDown ^ 2) 2 3 q11EdgeS003G024082P02AtanH3 q11EdgeS003G024082P02AtanH2 q11EdgeS003G024082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf969939c0bff38c : q11EdgeS003G024082P02AtanH1 = N3.frac (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanH1_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 1 5 = q11EdgeS003G024082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH1 = N3.frac (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf969939c0bff38c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P02AtanH2 = N3.frac (174412591414078250992414553546803884119155667594030398572230137565181754699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ccc15dc2d876355c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4904370328543813605625 : Int) * (174412591414078250992414553546803884119155667594030398572230137565181754699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-171076787651128175168124860109678164279629904995757311482524538247091177355872283950665495316375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH2) = N3.frac (-171076787651128175168124860109678164279629904995757311482524538247091177355872283950665495316375) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-171076787651128175168124860109678164279629904995757311482524538247091177355872283950665495316375 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH2)) = N3.frac (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH2)) = q11EdgeS003G024082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P02AtanDown ^ 2) 1 4 q11EdgeS003G024082P02AtanH2 q11EdgeS003G024082P02AtanH1 q11EdgeS003G024082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11b067d9caf3aaf3 : q11EdgeS003G024082P02AtanH0 = N3.frac (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanH0_exact : hsum (-q11EdgeS003G024082P02AtanDown ^ 2) 0 6 = q11EdgeS003G024082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge8 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (-4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P02AtanH0 = N3.frac (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11b067d9caf3aaf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P02AtanH1 = N3.frac (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf969939c0bff38c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4904370328543813605625 : Int) * (70316495397738904543867591443485541617609619332773784096769848519886159773405265866807083373590633 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-344858133635858308633326701988595510091880010147659186743515743988124095169940351497030210413050140319619935034456110625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH1) = N3.frac (-344858133635858308633326701988595510091880010147659186743515743988124095169940351497030210413050140319619935034456110625) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-344858133635858308633326701988595510091880010147659186743515743988124095169940351497030210413050140319619935034456110625 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH1)) = N3.frac (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P02AtanDown ^ 2)) * q11EdgeS003G024082P02AtanH1)) = q11EdgeS003G024082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P02AtanDown ^ 2) 0 5 q11EdgeS003G024082P02AtanH1 q11EdgeS003G024082P02AtanH0 q11EdgeS003G024082P02AtanH1_exact hBridge33
theorem q11EdgeS003G024082P02AtanP0_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0902041e5bd550d : q11EdgeS003G024082P02AtanP1 = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanP1_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP1 = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0902041e5bd550d
  have hBridge2 : q11EdgeS003G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge10 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4904370328543813605625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02AtanP0 * (q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4904370328543813605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4904370328543813605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P02AtanP0 * (q11EdgeS003G024082P02AtanDown ^ 2)) = q11EdgeS003G024082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02AtanDown ^ 2) 0 q11EdgeS003G024082P02AtanP0 q11EdgeS003G024082P02AtanP1 q11EdgeS003G024082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f83d38e0a109505 : q11EdgeS003G024082P02AtanP2 = N3.frac (24052848319500954207075621027662863031640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanP2_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP2 = N3.frac (24052848319500954207075621027662863031640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f83d38e0a109505
  have hBridge2 : q11EdgeS003G024082P02AtanP1 = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0902041e5bd550d
  have hBridge3 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge10 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4904370328543813605625 : Int) * (4904370328543813605625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24052848319500954207075621027662863031640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02AtanP1 * (q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (24052848319500954207075621027662863031640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24052848319500954207075621027662863031640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24052848319500954207075621027662863031640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P02AtanP1 * (q11EdgeS003G024082P02AtanDown ^ 2)) = q11EdgeS003G024082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02AtanDown ^ 2) 1 q11EdgeS003G024082P02AtanP1 q11EdgeS003G024082P02AtanP2 q11EdgeS003G024082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e5719a2e32a9e00 : q11EdgeS003G024082P02AtanP3 = N3.frac (117964075615125409751047479328220418997995815821522006740478515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanP3_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP3 = N3.frac (117964075615125409751047479328220418997995815821522006740478515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e5719a2e32a9e00
  have hBridge2 : q11EdgeS003G024082P02AtanP2 = N3.frac (24052848319500954207075621027662863031640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f83d38e0a109505
  have hBridge3 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge10 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24052848319500954207075621027662863031640625 : Int) * (4904370328543813605625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (117964075615125409751047479328220418997995815821522006740478515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02AtanP2 * (q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (117964075615125409751047479328220418997995815821522006740478515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117964075615125409751047479328220418997995815821522006740478515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (117964075615125409751047479328220418997995815821522006740478515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P02AtanP2 * (q11EdgeS003G024082P02AtanDown ^ 2)) = q11EdgeS003G024082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02AtanDown ^ 2) 2 q11EdgeS003G024082P02AtanP2 q11EdgeS003G024082P02AtanP3 q11EdgeS003G024082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22c177fc7112930d : q11EdgeS003G024082P02AtanP4 = N3.frac (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanP4_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP4 = N3.frac (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22c177fc7112930d
  have hBridge2 : q11EdgeS003G024082P02AtanP3 = N3.frac (117964075615125409751047479328220418997995815821522006740478515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e5719a2e32a9e00
  have hBridge3 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge10 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117964075615125409751047479328220418997995815821522006740478515625 : Int) * (4904370328543813605625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02AtanP3 * (q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P02AtanP3 * (q11EdgeS003G024082P02AtanDown ^ 2)) = q11EdgeS003G024082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02AtanDown ^ 2) 3 q11EdgeS003G024082P02AtanP3 q11EdgeS003G024082P02AtanP4 q11EdgeS003G024082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3b06bc219e1be5f : q11EdgeS003G024082P02AtanP5 = N3.frac (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanP5_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP5 = N3.frac (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3b06bc219e1be5f
  have hBridge2 : q11EdgeS003G024082P02AtanP4 = N3.frac (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22c177fc7112930d
  have hBridge3 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge10 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (578539512280919876876360613399790259331545369453273827907584132513559550219879150390625 : Int) * (4904370328543813605625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02AtanP4 * (q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P02AtanP4 * (q11EdgeS003G024082P02AtanDown ^ 2)) = q11EdgeS003G024082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02AtanDown ^ 2) 4 q11EdgeS003G024082P02AtanP4 q11EdgeS003G024082P02AtanP5 q11EdgeS003G024082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5288b41e49fad6a8 : q11EdgeS003G024082P02AtanP6 = N3.frac (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanP6_exact : (q11EdgeS003G024082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P02AtanP6 = N3.frac (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5288b41e49fad6a8
  have hBridge2 : q11EdgeS003G024082P02AtanP5 = N3.frac (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3b06bc219e1be5f
  have hBridge3 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70031209675 : Int) * (-70031209675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4904370328543813605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P02AtanDown ^ 2) = (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanDown) := pow_two q11EdgeS003G024082P02AtanDown
  have hBridge10 : (q11EdgeS003G024082P02AtanDown ^ 2) = N3.frac (4904370328543813605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2837372017920752702867852323121675276789732854878275233714591520977990592144637794129856601700687408447265625 : Int) * (4904370328543813605625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P02AtanP5 * (q11EdgeS003G024082P02AtanDown ^ 2)) = N3.frac (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P02AtanP5 * (q11EdgeS003G024082P02AtanDown ^ 2)) = q11EdgeS003G024082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P02AtanDown ^ 2) 5 q11EdgeS003G024082P02AtanP5 q11EdgeS003G024082P02AtanP6 q11EdgeS003G024082P02AtanP5_exact hBridge19
def q11EdgeS003G024082P02AtanSeries : QI := ⟨((-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225 : Rat) / (1287 * 2 ^ 520)), ((-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G024082P02AtanShifted : QI := ⟨((382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307 : Rat) / (613689422607421875 * 2 ^ 520)), ((382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G024082P02AtanPositive : QI := ⟨((2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411 : Rat) / (613689422607421875 * 2 ^ 520)), ((2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G024082P02AtanValue : QI := ⟨((1527688676159 : Rat) / 1099511627776), ((1527688676161 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ccffa640416e0884 : q11EdgeS003G024082P02AtanSeries.lo = N3.frac (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7d66a90796d4da4 : q11EdgeS003G024082P02AtanSeries.hi = N3.frac (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanSeries_exact : atser q11EdgeS003G024082P02AtanRatio = q11EdgeS003G024082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P02AtanRatio q11EdgeS003G024082P02AtanDown q11EdgeS003G024082P02AtanUp q11EdgeS003G024082P02AtanH0 q11EdgeS003G024082P02AtanP6 q11EdgeS003G024082P02AtanSeries
    q11EdgeS003G024082P02AtanDown_exact q11EdgeS003G024082P02AtanUp_exact q11EdgeS003G024082P02AtanH0_exact q11EdgeS003G024082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P02AtanDown = N3.frac (-70031209675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P02AtanUp = N3.frac (-35015604837) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082P02AtanH0 = N3.frac (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11b067d9caf3aaf3
  have hBridge7 : q11EdgeS003G024082P02AtanP6 = N3.frac (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5288b41e49fad6a8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-70031209675 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70031209674 rfl
  have hBridge11 : q11EdgeS003G024082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-70031209675 : Int) * (255297879796968092067302671326309580048548993479945468583491760553535990484497337916837859764320595171834794090267545733599 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-17878819349644418884849977587340396544341131241904269017936636726959573012278637908633399870133381684399555119395977372117323261370325 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanH0) = N3.frac (-17878819349644418884849977587340396544341131241904269017936636726959573012278637908633399870133381684399555119395977372117323261370325) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082P02AtanDown) = N3.frac (70031209675) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-70031209675) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (70031209675 : Int) * (13915523135731025318935862081464343610875583696373187606838987601452318178374405372019345576611169441227046410613119602203369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) = N3.frac (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) / (13 : Rat)) = N3.frac (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-17878819349644418884849977587340396544341131241904269017936636726959573012278637908633399870133381684399555119395977372117323261370325 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanH0) - (((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) / (13 : Rat))) = N3.frac (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-17878819349644418884849977587340396544341131241904269017936636726959573012278637908633399870133381684399555119395977372117323261370325 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (974520918455692918513131105303911378449474612178722238342652604682032628864552033261333168231940583085523876462603524167756736278533935546875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-280984162368139919252037182473671715069095070887627370163323410237549738286177806047407672416085178976562193820857792535474161877011984831529957270819389012975 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanH0) + (((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) / (13 : Rat))) = N3.frac (-280984162368139919252037182473671715069095070887627370163323410237549738286177806047407672416085178976562193820857792535474161877011984831529957270819389012975) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-35015604837 : Int) * 1099511627776 - (-70031209675 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G024082P02AtanUp - q11EdgeS003G024082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-280984162368139919252037182473671715069095070887627370163323410237549738286177806047407672416085178976562193820857792535474161877011984831529957270819389012975 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanH0) + (((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P02AtanUp - q11EdgeS003G024082P02AtanDown)) = N3.frac (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082P02AtanSeries.lo = N3.frac (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccffa640416e0884
  have hBridge53 : q11EdgeS003G024082P02AtanSeries.hi = N3.frac (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7d66a90796d4da4
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanH0) - (((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) / (13 : Rat))) = q11EdgeS003G024082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082P02AtanDown * q11EdgeS003G024082P02AtanH0) + (((-q11EdgeS003G024082P02AtanDown) * q11EdgeS003G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P02AtanUp - q11EdgeS003G024082P02AtanDown)) = q11EdgeS003G024082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9c5ef36c70daafd4 : q11EdgeS003G024082P02AtanShifted.lo = N3.frac (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c631b7c079d291 : q11EdgeS003G024082P02AtanShifted.hi = N3.frac (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanShifted_exact : atanS q11EdgeS003G024082P02AtanReduced = q11EdgeS003G024082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P02AtanReduced q11EdgeS003G024082P02AtanRatio q11EdgeS003G024082P02AtanIndex q11EdgeS003G024082P02AtanSeries q11EdgeS003G024082P02AtanShifted
    q11EdgeS003G024082P02AtanIndex_exact q11EdgeS003G024082P02AtanRatio_exact q11EdgeS003G024082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P02AtanSeries.lo = N3.frac (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccffa640416e0884
  have hBridge9 : q11EdgeS003G024082P02AtanSeries.hi = N3.frac (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7d66a90796d4da4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-280984162368140112207179036700869580669053921062080303159296621624552930131393533089868187597387764720529503745093243469201701472509770047363740420538627294225 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P02AtanSeries.lo) = N3.frac (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-280984162364122228867780500471883599434351265852128924353713592366394003279139952619546634062990345021919479653975095275120911553345543286830713247630193556463 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P02AtanSeries.hi) = N3.frac (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P02AtanShifted.lo = N3.frac (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c5ef36c70daafd4
  have hBridge21 : q11EdgeS003G024082P02AtanShifted.hi = N3.frac (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c631b7c079d291
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P02AtanSeries.lo) = q11EdgeS003G024082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P02AtanSeries.hi) = q11EdgeS003G024082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6a36ee089d465875 : q11EdgeS003G024082P02AtanPositive.lo = N3.frac (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_434c9714d1601847 : q11EdgeS003G024082P02AtanPositive.hi = N3.frac (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P02AtanPositive_exact : atanP q11EdgeS003G024082P02AtanMagnitude = q11EdgeS003G024082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P02AtanMagnitude q11EdgeS003G024082P02AtanReduced q11EdgeS003G024082P02AtanShifted q11EdgeS003G024082P02AtanPositive
    q11EdgeS003G024082P02AtanReduced_exact q11EdgeS003G024082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P02AtanMagnitude = N3.frac (9457408934692870501301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (9457408934692870501301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7723044309842870501300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P02AtanShifted.lo = N3.frac (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c5ef36c70daafd4
  have hBridge24 : q11EdgeS003G024082P02AtanShifted.hi = N3.frac (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c631b7c079d291
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (382045945719992197985737564291002658324747758169386701039385405171663442680741808392022298809751644662835353852581919298703109712083941766893366260227318480410060048900518469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P02AtanShifted.hi) = N3.frac (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (382045945718076321907974230580535283552731060505903495303125566834030614486054797177626133147257842097407688929558008677853228410239791879414154848053060697307651270514085307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P02AtanShifted.lo) = N3.frac (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P02AtanPositive.lo = N3.frac (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a36ee089d465875
  have hBridge46 : q11EdgeS003G024082P02AtanPositive.hi = N3.frac (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_434c9714d1601847
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P02AtanShifted.hi) = q11EdgeS003G024082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P02AtanShifted.lo) = q11EdgeS003G024082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P02AtanValue_exact : atanI q11EdgeS003G024082P02AtanArgument = q11EdgeS003G024082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P02AtanArgument q11EdgeS003G024082P02AtanMagnitude q11EdgeS003G024082P02AtanPositive q11EdgeS003G024082P02AtanValue
    q11EdgeS003G024082P02AtanMagnitude_exact q11EdgeS003G024082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P02AtanArgument = N3.frac (9457408934692870501301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (9457408934692870501301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9457408934692870501301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P02AtanPositive.lo = N3.frac (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a36ee089d465875
  have hBridge10 : q11EdgeS003G024082P02AtanPositive.hi = N3.frac (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_434c9714d1601847
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1527688676159 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1612913148815771198503777185293982852791489776126008926763080681173991324296252244517123456025547460041092367664231105037363964727604968843906542487040060810422456737842855936 rfl
  have hInt13 : (2926721622631507363438972239689768549808028358106602807230297784352996150774215570552064265147375119835261335575682808474186778210734929005550029736717673540087785627120340411 : Int) * 1099511627776 < ((1527688676159 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 493513707365396094849710384614577201659919380502703265269417314195870773690155831550260848386171865085503213571853800657067339859672281585910365016723395189577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P02AtanPositive.lo) = N3.frac (1527688676159) 1099511627776 := root129_rdn_cert (1527688676159 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1527688676161 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1613014329093469417588754230061265059352273337341652513944996906360337205397808733599667220040375462042629559631830378040662677632660776401485800846351146116188161206206332927 rfl
  have hInt17 : (2926721622633423239527267707681141761046812493619628813238814668473772539929065071743309741299800962781025922020765315720669637418759503421501397671828317575339278943025590853 : Int) * 1099511627776 ≤ (1527688676161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 493412527087697875764733339847294995099135819287059678087501089009524892588599342467717084371343863083966021604254527653768626954616474028331106657412309883811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G024082P02AtanPositive.hi) = N3.frac (1527688676161) 1099511627776 := root129_rup_cert (1527688676161 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P02AtanValue.lo = N3.frac (1527688676159) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P02AtanValue.hi = N3.frac (1527688676161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1527688676159 : Int) * 1099511627776 = (1527688676159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P02AtanPositive.lo) = q11EdgeS003G024082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1527688676161 : Int) * 1099511627776 = (1527688676161 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P02AtanPositive.hi) = q11EdgeS003G024082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P02 : EV := ⟨⟨((-231734617391 : Rat) / 1099511627776), ((-57933654347 : Rat) / 274877906944)⟩, ⟨((347013871053 : Rat) / 549755813888), ((694027742107 : Rat) / 1099511627776)⟩, ⟨((1527688676159 : Rat) / 1099511627776), ((1527688676161 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P02AtU_exact : edge q11EdgeS003G024082P02U q11EdgeS003G024082Y = q11EdgeS003G024082P02 := by
  refine q11Edge082_exact q11EdgeS003G024082P02U q11EdgeS003G024082Y q11EdgeS003G024082P02LogArgument q11EdgeS003G024082P02AtanArgument q11EdgeS003G024082P02LogValue q11EdgeS003G024082P02AtanValue q11EdgeS003G024082P02
    q11EdgeS003G024082P02LogArgument_exact q11EdgeS003G024082P02AtanArgument_exact q11EdgeS003G024082P02LogValue_exact q11EdgeS003G024082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P02U = N3.frac (9457408934692870501301) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (9457408934692870501301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9457408934692870501301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P02LogValue.lo = N3.frac (347013871053) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G024082P02LogValue.hi = N3.frac (694027742107) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (347013871053 : Int) * (549755813888 : Int) = (347013871053 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) = N3.frac (347013871053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (694027742107 : Int) * (1099511627776 : Int) = (694027742107 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) = N3.frac (694027742107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P02AtanValue.lo = N3.frac (1527688676159) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P02AtanValue.hi = N3.frac (1527688676161) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((347013871053 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-202741942835 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) - (1 : Rat)) = N3.frac (-202741942835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (562369431795318959780462067712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9457408934692870501301 : Int) * (-202741942835 : Int) * (562369431795318959780462067712000 : Int) = (-383482692320944039891365027025667 : Int) * 5114720186568947245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) - (1 : Rat))) = N3.frac (-383482692320944039891365027025667) (562369431795318959780462067712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1527688676159 : Int) * (8787022371801858746569719808 : Int) = (4139951871428276834298671875 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.lo) = N3.frac (4139951871428276834298671875) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (562369431795318959780462067712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (562369431795318959780462067712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-383482692320944039891365027025667 : Int) * 8787022371801858746569719808 + (4139951871428276834298671875 : Int) * 562369431795318959780462067712000) * (562369431795318959780462067712000 : Int) = (-118525772549534322496250027025667 : Int) * 562369431795318959780462067712000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.lo)) = N3.frac (-118525772549534322496250027025667) (562369431795318959780462067712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((694027742107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-405483885669 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) - (1 : Rat)) = N3.frac (-405483885669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9457408934692870501301 : Int) * (-405483885669 : Int) * (5623694317953189597804620677120000 : Int) = (-3834826923199982989978957399755369 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3834826923199982989978957399755369) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1527688676161 : Int) * (8787022371801858746569719808 : Int) = (4139951871433696723751328125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.hi) = N3.frac (4139951871433696723751328125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3834826923199982989978957399755369 : Int) * 8787022371801858746569719808 + (4139951871433696723751328125 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (-1185257725482417086778107399755369 : Int) * 5623694317953189597804620677120000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.hi)) = N3.frac (-1185257725482417086778107399755369) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (562369431795318959780462067712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-231734617391 : Int) * 562369431795318959780462067712000 ≤ (-118525772549534322496250027025667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135888850900291747553939877265408 rfl
  have hInt80 : (-118525772549534322496250027025667 : Int) * 1099511627776 < ((-231734617391 : Int)+1) * 562369431795318959780462067712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426480580895027212226522190446591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.lo))) = N3.frac (-231734617391) 1099511627776 := root129_rdn_cert (-231734617391 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-231734617388 : Int)-1) * 5623694317953189597804620677120000 < (-1185257725482417086778107399755369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4323939109075852563104793054150655 rfl
  have hInt84 : (-1185257725482417086778107399755369 : Int) * 1099511627776 ≤ (-231734617388 : Int) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1299755208877337034699827622969344 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.hi))) = N3.frac (-231734617388) 1099511627776 := root129_rup_cert (-231734617388 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P02.g.lo = N3.frac (-231734617391) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-231734617391 : Int) * 1099511627776 = (-231734617391 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.lo))) = q11EdgeS003G024082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P02.g.hi = N3.frac (-57933654347) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-231734617388 : Int) * 274877906944 = (-57933654347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P02AtanValue.hi))) = q11EdgeS003G024082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P02.l.lo = N3.frac (347013871053) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (347013871053 : Int) * 549755813888 = (347013871053 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.lo) = q11EdgeS003G024082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P02.l.hi = N3.frac (694027742107) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (694027742107 : Int) * 1099511627776 = (694027742107 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P02LogValue.hi) = q11EdgeS003G024082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P02.a.lo = N3.frac (1527688676159) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1527688676159 : Int) * 1099511627776 = (1527688676159 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P02AtanValue.lo = q11EdgeS003G024082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P02.a.hi = N3.frac (1527688676161) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1527688676161 : Int) * 1099511627776 = (1527688676161 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P02AtanValue.hi = q11EdgeS003G024082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P02_exact : edge (q11EdgeS003G024082X - pinnedEdge 2) q11EdgeS003G024082Y = q11EdgeS003G024082P02 := by
  rw [q11EdgeS003G024082P02U_exact]
  exact q11EdgeS003G024082P02AtU_exact

end Li2Lean.P0.Q11Data
end
