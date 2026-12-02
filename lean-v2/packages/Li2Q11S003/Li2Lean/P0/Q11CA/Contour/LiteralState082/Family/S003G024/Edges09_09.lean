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
def q11EdgeS003G024082F00U : Rat := ((14572129121261817746301 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082F00LogArgument : Rat := ((215354967778657797889125832795120134799182601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082F00AtanArgument : Rat := ((14572129121261817746301 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082F00U_exact : q11EdgeS003G024082X + frequencyEdge 0 = q11EdgeS003G024082F00U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 2 + (1 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (14572129121261817746301 : Int) * 5114720186568947245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G024082X + frequencyEdge 0) = N3.frac (14572129121261817746301) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082F00U = N3.frac (14572129121261817746301) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14572129121261817746301 : Int) * 5114720186568947245000 = (14572129121261817746301 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X + frequencyEdge 0) = q11EdgeS003G024082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082F00LogArgument_exact : q11EdgeS003G024082F00U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082F00LogArgument := by
  have hBridge1 : q11EdgeS003G024082F00U = N3.frac (14572129121261817746301) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14572129121261817746301 : Int) * (14572129121261817746301 : Int) * (26160362586895886513864876107593090025000000 : Int) = (212346947126726716651603332795120134799182601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082F00U * q11EdgeS003G024082F00U) = N3.frac (212346947126726716651603332795120134799182601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00U ^ 2) = (q11EdgeS003G024082F00U * q11EdgeS003G024082F00U) := pow_two q11EdgeS003G024082F00U
  have hBridge8 : (q11EdgeS003G024082F00U ^ 2) = N3.frac (212346947126726716651603332795120134799182601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((212346947126726716651603332795120134799182601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (215354967778657797889125832795120134799182601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082F00U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (215354967778657797889125832795120134799182601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082F00LogArgument = N3.frac (215354967778657797889125832795120134799182601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215354967778657797889125832795120134799182601 : Int) * 26160362586895886513864876107593090025000000 = (215354967778657797889125832795120134799182601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082F00U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082F00AtanArgument_exact : q11EdgeS003G024082F00U / q11EdgeS003G024082Y = q11EdgeS003G024082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G024082F00U = N3.frac (14572129121261817746301) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14572129121261817746301 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (14572129121261817746301 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082F00U / q11EdgeS003G024082Y) = N3.frac (14572129121261817746301) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082F00AtanArgument = N3.frac (14572129121261817746301) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14572129121261817746301 : Int) * 1734364624850000000000 = (14572129121261817746301 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082F00U / q11EdgeS003G024082Y) = q11EdgeS003G024082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082F00LogK : Int := 3
def q11EdgeS003G024082F00LogDown : Rat := ((70713281635 : Rat) / 68719476736)
def q11EdgeS003G024082F00LogUp : Rat := ((1131412506161 : Rat) / 1099511627776)
def q11EdgeS003G024082F00LogY : Rat := ((1993804899 : Rat) / 139432758371)
theorem q11EdgeS003G024082F00LogK_exact : logRed q11EdgeS003G024082F00LogArgument = q11EdgeS003G024082F00LogK := by
  have hBridge1 : q11EdgeS003G024082F00LogArgument = N3.frac (215354967778657797889125832795120134799182601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4494026502043010514671352575336436582422599 : Int) * 215354967778657797889125832795120134799182601 + (36995317986483015608293333611930034561917182 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082F00LogArgument.num = (215354967778657797889125832795120134799182601 : Int) ∧ q11EdgeS003G024082F00LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (-4494026502043010514671352575336436582422599) (36995317986483015608293333611930034561917182) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 215354967778657797889125832795120134799182601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (215354967778657797889125832795120134799182601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 215354967778657797889125832795120134799182601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209282900695167092110919008860744720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215354967778657797889125832795120134799182601 : Int) * 1 * (209282900695167092110919008860744720200000000 : Int) = (215354967778657797889125832795120134799182601 : Int) * 26160362586895886513864876107593090025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082F00LogArgument / pow2z (3 : Int)) = N3.frac (215354967778657797889125832795120134799182601) (209282900695167092110919008860744720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (209282900695167092110919008860744720200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209282900695167092110919008860744720199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (215354967778657797889125832795120134799182601 : Int) * 3 ≤ (4 : Int) * 209282900695167092110919008860744720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191066699444694974776298537057618476402452197 rfl
  have hBridge42 : (q11EdgeS003G024082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (209282900695167092110919008860744720200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209282900695167092110919008860744720199999999 rfl
  have hInt45 : (2 : Int) * 209282900695167092110919008860744720200000000 ≤ (215354967778657797889125832795120134799182601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227499101945639209445539480663870963997547803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G024082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 215354967778657797889125832795120134799182601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G024082F00LogDown_exact : rdn (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK) = q11EdgeS003G024082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogArgument = N3.frac (215354967778657797889125832795120134799182601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209282900695167092110919008860744720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215354967778657797889125832795120134799182601 : Int) * 1 * (209282900695167092110919008860744720200000000 : Int) = (215354967778657797889125832795120134799182601 : Int) * 26160362586895886513864876107593090025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK) = N3.frac (215354967778657797889125832795120134799182601) (209282900695167092110919008860744720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (209282900695167092110919008860744720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131412506160 : Int) * 209282900695167092110919008860744720200000000 ≤ (215354967778657797889125832795120134799182601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6660344373920670335712997051828067767525376 rfl
  have hInt18 : (215354967778657797889125832795120134799182601 : Int) * 1099511627776 < ((1131412506160 : Int)+1) * 209282900695167092110919008860744720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202622556321246421775206011808916652432474623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK)) = N3.frac (1131412506160) 1099511627776 := root129_rdn_cert (1131412506160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F00LogDown = N3.frac (70713281635) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131412506160 : Int) * 68719476736 = (70713281635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK)) = q11EdgeS003G024082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F00LogUp_exact : rup (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK) = q11EdgeS003G024082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogArgument = N3.frac (215354967778657797889125832795120134799182601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209282900695167092110919008860744720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215354967778657797889125832795120134799182601 : Int) * 1 * (209282900695167092110919008860744720200000000 : Int) = (215354967778657797889125832795120134799182601 : Int) * 26160362586895886513864876107593090025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK) = N3.frac (215354967778657797889125832795120134799182601) (209282900695167092110919008860744720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (209282900695167092110919008860744720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131412506161 : Int)-1) * 209282900695167092110919008860744720200000000 < (215354967778657797889125832795120134799182601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6660344373920670335712997051828067767525375 rfl
  have hInt18 : (215354967778657797889125832795120134799182601 : Int) * 1099511627776 ≤ (1131412506161 : Int) * 209282900695167092110919008860744720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202622556321246421775206011808916652432474624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK)) = N3.frac (1131412506161) 1099511627776 := root129_rup_cert (1131412506161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F00LogUp = N3.frac (1131412506161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131412506161 : Int) * 1099511627776 = (1131412506161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082F00LogArgument / pow2z q11EdgeS003G024082F00LogK)) = q11EdgeS003G024082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F00LogY_exact : logCoordinate q11EdgeS003G024082F00LogDown = q11EdgeS003G024082F00LogY := by
  have hBridge1 : q11EdgeS003G024082F00LogDown = N3.frac (70713281635) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70713281635 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (1993804899 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082F00LogDown - (1 : Rat)) = N3.frac (1993804899) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70713281635 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139432758371 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082F00LogDown + (1 : Rat)) = N3.frac (139432758371) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1993804899 : Int) * 68719476736 * (139432758371 : Int) = (1993804899 : Int) * 68719476736 * (139432758371 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082F00LogDown - (1 : Rat)) / (q11EdgeS003G024082F00LogDown + (1 : Rat))) = N3.frac (1993804899) (139432758371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082F00LogDown = ((q11EdgeS003G024082F00LogDown - (1 : Rat)) / (q11EdgeS003G024082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082F00LogDown = N3.frac (1993804899) (139432758371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt23 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1993804899 : Int) * 139432758371 = (1993804899 : Int) * 139432758371 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082F00LogDown = q11EdgeS003G024082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082F00LogH0 : Rat := ((1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052 : Rat) / 1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385)
def q11EdgeS003G024082F00LogH1 : Rat := ((55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801 : Rat) / 165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955)
def q11EdgeS003G024082F00LogH2 : Rat := ((565904404772284687588215791583102489331553673017943386630584030059872 : Rat) / 2829108761016300088227630531297522740536527093837340514376927253282585)
def q11EdgeS003G024082F00LogH3 : Rat := ((4158349950555000087956636986237858615294186471 : Rat) / 29103820369501049249324368179038172346307759837)
def q11EdgeS003G024082F00LogH4 : Rat := ((213892212498179863911860 : Rat) / 1924707916587621386790459)
def q11EdgeS003G024082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F00LogP1 : Rat := ((3975257975276400201 : Rat) / 19441494106945670573641)
def q11EdgeS003G024082F00LogP2 : Rat := ((15802675969998624831710103021112840401 : Rat) / 377971693110403237004212573753742498003996881)
def q11EdgeS003G024082F00LogP3 : Rat := ((62819713680445756915734109795958675827743744305517320601 : Rat) / 7348334444198182047344494886487072053341628815161923413966044813721)
def q11EdgeS003G024082F00LogP4 : Rat := ((249724567812771978222221079927016396864837092793350777522294635798097840801 : Rat) / 142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161)
def q11EdgeS003G024082F00LogP5 : Rat := ((992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001 : Rat) / 2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201)
def q11EdgeS003G024082F00LogP6 : Rat := ((3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201 : Rat) / 53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841)
theorem q11EdgeS003G024082F00LogH6_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 6 0 = q11EdgeS003G024082F00LogH6 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082F00LogH5_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 5 1 = q11EdgeS003G024082F00LogH5 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3975257975276400201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19441494106945670573641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH6)) = q11EdgeS003G024082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 5 0 q11EdgeS003G024082F00LogH6 q11EdgeS003G024082F00LogH5 q11EdgeS003G024082F00LogH6_exact hBridge32
theorem q11EdgeS003G024082F00LogH4_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 4 2 = q11EdgeS003G024082F00LogH4 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH4 = N3.frac (213892212498179863911860) (1924707916587621386790459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213856435176402376310051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3975257975276400201 : Int) * (1 : Int) * (213856435176402376310051 : Int) = (3975257975276400201 : Int) * 19441494106945670573641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH5) = N3.frac (3975257975276400201) (213856435176402376310051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213856435176402376310051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1924707916587621386790459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213856435176402376310051 + (3975257975276400201 : Int) * 9) * (1924707916587621386790459 : Int) = (213892212498179863911860 : Int) * 9 * 213856435176402376310051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH5)) = N3.frac (213892212498179863911860) (1924707916587621386790459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1924707916587621386790459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1924707916587621386790459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213892212498179863911860 : Int) * 1924707916587621386790459 = (213892212498179863911860 : Int) * 1924707916587621386790459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH5)) = q11EdgeS003G024082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 4 1 q11EdgeS003G024082F00LogH5 q11EdgeS003G024082F00LogH4 q11EdgeS003G024082F00LogH5_exact hBridge32
theorem q11EdgeS003G024082F00LogH3_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 3 3 = q11EdgeS003G024082F00LogH3 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH3 = N3.frac (4158349950555000087956636986237858615294186471) (29103820369501049249324368179038172346307759837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F00LogH4 = N3.frac (213892212498179863911860) (1924707916587621386790459) := rfl
  have hInt19 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1924707916587621386790459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4157688624214435607046338311291167478043965691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3975257975276400201 : Int) * (213892212498179863911860 : Int) * (4157688624214435607046338311291167478043965691 : Int) = (94475191509211558614096420955876750031540 : Int) * 19441494106945670573641 * 1924707916587621386790459 := rfl
  have hBridge23 : ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH4) = N3.frac (94475191509211558614096420955876750031540) (4157688624214435607046338311291167478043965691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4157688624214435607046338311291167478043965691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29103820369501049249324368179038172346307759837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4157688624214435607046338311291167478043965691 + (94475191509211558614096420955876750031540 : Int) * 7) * (29103820369501049249324368179038172346307759837 : Int) = (4158349950555000087956636986237858615294186471 : Int) * 7 * 4157688624214435607046338311291167478043965691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH4)) = N3.frac (4158349950555000087956636986237858615294186471) (29103820369501049249324368179038172346307759837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29103820369501049249324368179038172346307759837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29103820369501049249324368179038172346307759837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4158349950555000087956636986237858615294186471 : Int) * 29103820369501049249324368179038172346307759837 = (4158349950555000087956636986237858615294186471 : Int) * 29103820369501049249324368179038172346307759837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH4)) = q11EdgeS003G024082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 3 2 q11EdgeS003G024082F00LogH4 q11EdgeS003G024082F00LogH3 q11EdgeS003G024082F00LogH4_exact hBridge32
theorem q11EdgeS003G024082F00LogH2_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 2 4 = q11EdgeS003G024082F00LogH2 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH2 = N3.frac (565904404772284687588215791583102489331553673017943386630584030059872) (2829108761016300088227630531297522740536527093837340514376927253282585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F00LogH3 = N3.frac (4158349950555000087956636986237858615294186471) (29103820369501049249324368179038172346307759837) := rfl
  have hInt19 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29103820369501049249324368179038172346307759837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565821752203260017645526106259504548107305418767468102875385450656517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3975257975276400201 : Int) * (4158349950555000087956636986237858615294186471 : Int) * (565821752203260017645526106259504548107305418767468102875385450656517 : Int) = (16530513804933988537937064719588244849650850095056751039715880671 : Int) * 19441494106945670573641 * 29103820369501049249324368179038172346307759837 := rfl
  have hBridge23 : ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH3) = N3.frac (16530513804933988537937064719588244849650850095056751039715880671) (565821752203260017645526106259504548107305418767468102875385450656517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565821752203260017645526106259504548107305418767468102875385450656517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2829108761016300088227630531297522740536527093837340514376927253282585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565821752203260017645526106259504548107305418767468102875385450656517 + (16530513804933988537937064719588244849650850095056751039715880671 : Int) * 5) * (2829108761016300088227630531297522740536527093837340514376927253282585 : Int) = (565904404772284687588215791583102489331553673017943386630584030059872 : Int) * 5 * 565821752203260017645526106259504548107305418767468102875385450656517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH3)) = N3.frac (565904404772284687588215791583102489331553673017943386630584030059872) (2829108761016300088227630531297522740536527093837340514376927253282585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2829108761016300088227630531297522740536527093837340514376927253282585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2829108761016300088227630531297522740536527093837340514376927253282585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (565904404772284687588215791583102489331553673017943386630584030059872 : Int) * 2829108761016300088227630531297522740536527093837340514376927253282585 = (565904404772284687588215791583102489331553673017943386630584030059872 : Int) * 2829108761016300088227630531297522740536527093837340514376927253282585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH3)) = q11EdgeS003G024082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 2 3 q11EdgeS003G024082F00LogH3 q11EdgeS003G024082F00LogH2 q11EdgeS003G024082F00LogH3_exact hBridge32
theorem q11EdgeS003G024082F00LogH1_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 1 5 = q11EdgeS003G024082F00LogH1 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH1 = N3.frac (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801) (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F00LogH2 = N3.frac (565904404772284687588215791583102489331553673017943386630584030059872) (2829108761016300088227630531297522740536527093837340514376927253282585) := rfl
  have hInt19 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2829108761016300088227630531297522740536527093837340514376927253282585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55002101305206765640127822243152059168060192706633384513917135897260824233250678657225341985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3975257975276400201 : Int) * (565904404772284687588215791583102489331553673017943386630584030059872 : Int) * (55002101305206765640127822243152059168060192706633384513917135897260824233250678657225341985 : Int) = (2249615998315068854531283188390271095982554794059963556666185373074460034135138662834272 : Int) * 19441494106945670573641 * 2829108761016300088227630531297522740536527093837340514376927253282585 := rfl
  have hBridge23 : ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH2) = N3.frac (2249615998315068854531283188390271095982554794059963556666185373074460034135138662834272) (55002101305206765640127822243152059168060192706633384513917135897260824233250678657225341985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55002101305206765640127822243152059168060192706633384513917135897260824233250678657225341985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55002101305206765640127822243152059168060192706633384513917135897260824233250678657225341985 + (2249615998315068854531283188390271095982554794059963556666185373074460034135138662834272 : Int) * 3) * (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 : Int) = (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801 : Int) * 3 * 55002101305206765640127822243152059168060192706633384513917135897260824233250678657225341985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH2)) = N3.frac (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801) (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801 : Int) * 165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 = (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801 : Int) * 165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH2)) = q11EdgeS003G024082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 1 4 q11EdgeS003G024082F00LogH2 q11EdgeS003G024082F00LogH1 q11EdgeS003G024082F00LogH2_exact hBridge32
theorem q11EdgeS003G024082F00LogH0_exact : hsum (q11EdgeS003G024082F00LogY ^ 2) 0 6 = q11EdgeS003G024082F00LogH0 := by
  have hBridge1 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt2 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge6 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge8 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F00LogH0 = N3.frac (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052) (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F00LogH1 = N3.frac (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801) (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955) := rfl
  have hInt19 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3975257975276400201 : Int) * (55008850153201710846691416092717229981348140371015564404587134453380047613353084073213844801 : Int) * (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) = (72891456760766510022025962619395631832088324421435644499328683131250876421929944747536394382464581131326401667 : Int) * 19441494106945670573641 * 165006303915620296920383466729456177504180578119900153541751407691782472699752035971676025955 := rfl
  have hBridge23 : ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH1) = N3.frac (72891456760766510022025962619395631832088324421435644499328683131250876421929944747536394382464581131326401667) (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 + (72891456760766510022025962619395631832088324421435644499328683131250876421929944747536394382464581131326401667 : Int) * 1) * (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) = (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052 : Int) * 1 * 1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH1)) = N3.frac (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052) (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052 : Int) * 1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 = (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052 : Int) * 1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F00LogY ^ 2) * q11EdgeS003G024082F00LogH1)) = q11EdgeS003G024082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 0 5 q11EdgeS003G024082F00LogH1 q11EdgeS003G024082F00LogH0 q11EdgeS003G024082F00LogH1_exact hBridge32
theorem q11EdgeS003G024082F00LogP0_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F00LogP0 := by
  have hBridge1 : q11EdgeS003G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082F00LogP1_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F00LogP1 := by
  have hBridge1 : q11EdgeS003G024082F00LogP1 = N3.frac (3975257975276400201) (19441494106945670573641) := rfl
  have hBridge2 : q11EdgeS003G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt4 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge8 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge10 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3975257975276400201 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 1 * 19441494106945670573641 := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogP0 * (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3975257975276400201 : Int) * 19441494106945670573641 = (3975257975276400201 : Int) * 19441494106945670573641 := rfl
  have hBridge19 : (q11EdgeS003G024082F00LogP0 * (q11EdgeS003G024082F00LogY ^ 2)) = q11EdgeS003G024082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 0 q11EdgeS003G024082F00LogP0 q11EdgeS003G024082F00LogP1 q11EdgeS003G024082F00LogP0_exact hBridge19
theorem q11EdgeS003G024082F00LogP2_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F00LogP2 := by
  have hBridge1 : q11EdgeS003G024082F00LogP2 = N3.frac (15802675969998624831710103021112840401) (377971693110403237004212573753742498003996881) := rfl
  have hBridge2 : q11EdgeS003G024082F00LogP1 = N3.frac (3975257975276400201) (19441494106945670573641) := rfl
  have hBridge3 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt4 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge8 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge10 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge9.trans hBridge8
  have hInt11 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (377971693110403237004212573753742498003996881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3975257975276400201 : Int) * (3975257975276400201 : Int) * (377971693110403237004212573753742498003996881 : Int) = (15802675969998624831710103021112840401 : Int) * 19441494106945670573641 * 19441494106945670573641 := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogP1 * (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (15802675969998624831710103021112840401) (377971693110403237004212573753742498003996881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (377971693110403237004212573753742498003996881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (377971693110403237004212573753742498003996881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15802675969998624831710103021112840401 : Int) * 377971693110403237004212573753742498003996881 = (15802675969998624831710103021112840401 : Int) * 377971693110403237004212573753742498003996881 := rfl
  have hBridge19 : (q11EdgeS003G024082F00LogP1 * (q11EdgeS003G024082F00LogY ^ 2)) = q11EdgeS003G024082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 1 q11EdgeS003G024082F00LogP1 q11EdgeS003G024082F00LogP2 q11EdgeS003G024082F00LogP1_exact hBridge19
theorem q11EdgeS003G024082F00LogP3_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F00LogP3 := by
  have hBridge1 : q11EdgeS003G024082F00LogP3 = N3.frac (62819713680445756915734109795958675827743744305517320601) (7348334444198182047344494886487072053341628815161923413966044813721) := rfl
  have hBridge2 : q11EdgeS003G024082F00LogP2 = N3.frac (15802675969998624831710103021112840401) (377971693110403237004212573753742498003996881) := rfl
  have hBridge3 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt4 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge8 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge10 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge9.trans hBridge8
  have hInt11 : (377971693110403237004212573753742498003996881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7348334444198182047344494886487072053341628815161923413966044813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15802675969998624831710103021112840401 : Int) * (3975257975276400201 : Int) * (7348334444198182047344494886487072053341628815161923413966044813721 : Int) = (62819713680445756915734109795958675827743744305517320601 : Int) * 377971693110403237004212573753742498003996881 * 19441494106945670573641 := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogP2 * (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (62819713680445756915734109795958675827743744305517320601) (7348334444198182047344494886487072053341628815161923413966044813721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7348334444198182047344494886487072053341628815161923413966044813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7348334444198182047344494886487072053341628815161923413966044813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62819713680445756915734109795958675827743744305517320601 : Int) * 7348334444198182047344494886487072053341628815161923413966044813721 = (62819713680445756915734109795958675827743744305517320601 : Int) * 7348334444198182047344494886487072053341628815161923413966044813721 := rfl
  have hBridge19 : (q11EdgeS003G024082F00LogP2 * (q11EdgeS003G024082F00LogY ^ 2)) = q11EdgeS003G024082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 2 q11EdgeS003G024082F00LogP2 q11EdgeS003G024082F00LogP3 q11EdgeS003G024082F00LogP2_exact hBridge19
theorem q11EdgeS003G024082F00LogP4_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F00LogP4 := by
  have hBridge1 : q11EdgeS003G024082F00LogP4 = N3.frac (249724567812771978222221079927016396864837092793350777522294635798097840801) (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161) := rfl
  have hBridge2 : q11EdgeS003G024082F00LogP3 = N3.frac (62819713680445756915734109795958675827743744305517320601) (7348334444198182047344494886487072053341628815161923413966044813721) := rfl
  have hBridge3 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt4 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge8 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge10 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge9.trans hBridge8
  have hInt11 : (7348334444198182047344494886487072053341628815161923413966044813721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62819713680445756915734109795958675827743744305517320601 : Int) * (3975257975276400201 : Int) * (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 : Int) = (249724567812771978222221079927016396864837092793350777522294635798097840801 : Int) * 7348334444198182047344494886487072053341628815161923413966044813721 * 19441494106945670573641 := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogP3 * (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (249724567812771978222221079927016396864837092793350777522294635798097840801) (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249724567812771978222221079927016396864837092793350777522294635798097840801 : Int) * 142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 = (249724567812771978222221079927016396864837092793350777522294635798097840801 : Int) * 142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 := rfl
  have hBridge19 : (q11EdgeS003G024082F00LogP3 * (q11EdgeS003G024082F00LogY ^ 2)) = q11EdgeS003G024082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 3 q11EdgeS003G024082F00LogP3 q11EdgeS003G024082F00LogP4 q11EdgeS003G024082F00LogP3_exact hBridge19
theorem q11EdgeS003G024082F00LogP5_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F00LogP5 := by
  have hBridge1 : q11EdgeS003G024082F00LogP5 = N3.frac (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001) (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201) := rfl
  have hBridge2 : q11EdgeS003G024082F00LogP4 = N3.frac (249724567812771978222221079927016396864837092793350777522294635798097840801) (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161) := rfl
  have hBridge3 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt4 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge8 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge10 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge9.trans hBridge8
  have hInt11 : (142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249724567812771978222221079927016396864837092793350777522294635798097840801 : Int) * (3975257975276400201 : Int) * (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 : Int) = (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001 : Int) * 142862600792744845818513824008187166670286214822424375360823729603274868138313451057728161 * 19441494106945670573641 := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogP4 * (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001) (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001 : Int) * 2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 = (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001 : Int) * 2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 := rfl
  have hBridge19 : (q11EdgeS003G024082F00LogP4 * (q11EdgeS003G024082F00LogY ^ 2)) = q11EdgeS003G024082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 4 q11EdgeS003G024082F00LogP4 q11EdgeS003G024082F00LogP5 q11EdgeS003G024082F00LogP4_exact hBridge19
theorem q11EdgeS003G024082F00LogP6_exact : (q11EdgeS003G024082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F00LogP6 := by
  have hBridge1 : q11EdgeS003G024082F00LogP6 = N3.frac (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201) (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841) := rfl
  have hBridge2 : q11EdgeS003G024082F00LogP5 = N3.frac (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001) (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201) := rfl
  have hBridge3 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hInt4 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge8 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge10 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge9.trans hBridge8
  have hInt11 : (2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (992719579820174034022498975340773878750973047626319447598290297626777450790271676590062401001 : Int) * (3975257975276400201 : Int) * (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 : Int) = (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201 : Int) * 2777462411415080805186035454830832164693119966588797370888962778384817349941162169423899022823747234219110004201 * 19441494106945670573641 := rfl
  have hBridge15 : (q11EdgeS003G024082F00LogP5 * (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201) (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201 : Int) * 53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 = (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201 : Int) * 53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 := rfl
  have hBridge19 : (q11EdgeS003G024082F00LogP5 * (q11EdgeS003G024082F00LogY ^ 2)) = q11EdgeS003G024082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00LogY ^ 2) 5 q11EdgeS003G024082F00LogP5 q11EdgeS003G024082F00LogP6 q11EdgeS003G024082F00LogP5_exact hBridge19
def q11EdgeS003G024082F00LogPositive : QI := ⟨((1158908506377 : Rat) / 549755813888), ((579454253189 : Rat) / 274877906944)⟩
theorem q11EdgeS003G024082F00LogPositive_exact : logPos q11EdgeS003G024082F00LogArgument q11EdgeS003G024082F00LogK = q11EdgeS003G024082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082F00LogArgument q11EdgeS003G024082F00LogK q11EdgeS003G024082F00LogDown q11EdgeS003G024082F00LogUp q11EdgeS003G024082F00LogY q11EdgeS003G024082F00LogH0 q11EdgeS003G024082F00LogP6 q11EdgeS003G024082F00LogPositive
    q11EdgeS003G024082F00LogDown_exact q11EdgeS003G024082F00LogUp_exact q11EdgeS003G024082F00LogY_exact q11EdgeS003G024082F00LogH0_exact q11EdgeS003G024082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00LogDown = N3.frac (70713281635) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G024082F00LogUp = N3.frac (1131412506161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082F00LogY = N3.frac (1993804899) (139432758371) := rfl
  have hBridge7 : q11EdgeS003G024082F00LogH0 = N3.frac (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052) (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385) := rfl
  have hBridge8 : q11EdgeS003G024082F00LogP6 = N3.frac (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201) (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70713281635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70713281634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139432758371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139432758370 rfl
  have hInt15 : (0 : Int) * 139432758371 ≤ (1993804899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993804899 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G024082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1993804899 : Int) * (1069395919851566876506645676072489779038683275461108423436749998361285930603769365172948660181525149755488678019052 : Int) * (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) = (2132166823970665391205078155010497200574754225123724458618358563370973860377569388147945020945411072874201978373419492935748 : Int) * 139432758371 * 1069323028394806109996623650109870383406851187136686987792250669678154679727347435228201123787142685174357351617385 := rfl
  have hBridge21 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0) = N3.frac (2132166823970665391205078155010497200574754225123724458618358563370973860377569388147945020945411072874201978373419492935748) (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2132166823970665391205078155010497200574754225123724458618358563370973860377569388147945020945411072874201978373419492935748 : Int) * (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) = (4264333647941330782410156310020994401149508450247448917236717126741947720755138776295890041890822145748403956746838985871496 : Int) * 1 * 149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) = N3.frac (4264333647941330782410156310020994401149508450247448917236717126741947720755138776295890041890822145748403956746838985871496) (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7529092750211310086954773535539273338463885148758538248444857729462500398645845021063479630526778301823952465527379033976591733992361690459705011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1993804899 : Int) * (3946316426893183786034792028011539259482972590168899783272195370212347040324588645161965065580973475214219001201 : Int) * (7529092750211310086954773535539273338463885148758538248444857729462500398645845021063479630526778301823952465527379033976591733992361690459705011 : Int) = (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * 139432758371 * 53998019103789405065407257140199299073248950526985757557296124600114688773518311142408774534124347950313221057860549681663241589865841 := rfl
  have hBridge31 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) = N3.frac (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699) (7529092750211310086954773535539273338463885148758538248444857729462500398645845021063479630526778301823952465527379033976591733992361690459705011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139432758371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1993804899 : Int) * (1993804899 : Int) * (19441494106945670573641 : Int) = (3975257975276400201 : Int) * 139432758371 * 139432758371 := rfl
  have hBridge36 : (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) = N3.frac (3975257975276400201) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G024082F00LogY ^ 2) = (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogY) := pow_two q11EdgeS003G024082F00LogY
  have hBridge38 : (q11EdgeS003G024082F00LogY ^ 2) = N3.frac (3975257975276400201) (19441494106945670573641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19441494106945670573641 - (3975257975276400201 : Int) * 1) * (19441494106945670573641 : Int) = (19437518848970394173440 : Int) * 1 * 19441494106945670573641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2)) = N3.frac (19437518848970394173440) (19441494106945670573641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7529092750211310086954773535539273338463885148758538248444857729462500398645845021063479630526778301823952465527379033976591733992361690459705011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19441494106945670573641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7527553255055370379115909563424681240341311367583587862014266128510902714783959253394609271229985264497484776071138443722987149789350032824074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19437518848970394173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * 19441494106945670573641 * (7527553255055370379115909563424681240341311367583587862014266128510902714783959253394609271229985264497484776071138443722987149789350032824074240 : Int) = (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * 7529092750211310086954773535539273338463885148758538248444857729462500398645845021063479630526778301823952465527379033976591733992361690459705011 * (19437518848970394173440 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))) = N3.frac (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699) (7527553255055370379115909563424681240341311367583587862014266128510902714783959253394609271229985264497484776071138443722987149789350032824074240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7527553255055370379115909563424681240341311367583587862014266128510902714783959253394609271229985264497484776071138443722987149789350032824074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * (3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 : Int) = (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * 1 * 7527553255055370379115909563424681240341311367583587862014266128510902714783959253394609271229985264497484776071138443722987149789350032824074240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2)))) = N3.frac (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699) (3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G024082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G024082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G024082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G024082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1131412506161 : Int) * 68719476736 - (70713281635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS003G024082F00LogUp - q11EdgeS003G024082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131412506160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70713281635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1131412506160 : Int) = (1 : Int) * 1099511627776 * (70713281635 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G024082F00LogUp - q11EdgeS003G024082F00LogDown) / q11EdgeS003G024082F00LogDown) = N3.frac (1) (1131412506160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4264333647941330782410156310020994401149508450247448917236717126741947720755138776295890041890822145748403956746838985871496 : Int) * 3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 - (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * 149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835) * (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) = (8288806566015829800686034928240053534157969289575038405594890203732439240628099216690258997757105706541919585811093812518400873799647504964981801 : Int) * 149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 * 3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) = N3.frac (8288806566015829800686034928240053534157969289575038405594890203732439240628099216690258997757105706541919585811093812518400873799647504964981801) (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G024082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8288806566015829800686034928240053534157969289575038405594890203732439240628099216690258997757105706541919585811093812518400873799647504964981801 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240) * (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 : Int) = (58263151548208044336311143485905006412611900921802248900181896650624658194179315172300304128872626530319507061141703368440212135136248876159735041791177109938649 : Int) * 289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogK : Rat) * L2.lo)) = N3.frac (58263151548208044336311143485905006412611900921802248900181896650624658194179315172300304128872626530319507061141703368440212135136248876159735041791177109938649) (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4264333647941330782410156310020994401149508450247448917236717126741947720755138776295890041890822145748403956746838985871496 : Int) * 3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 + (7868185024943805182303536129895552204087982957361471625328141379614496199287315390883698596222201196071164919053440683699 : Int) * 149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835) * (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) = (8288806566015829800687246628733894880156044034139042320634319753107872907258399750462719630171795953112115675394912031502595833197181734830271447 : Int) * 149098659438718972326553673031593604771696609361984180118296714371497077795586127096940340538003326458416292613274328747879835 * 3763776627527685189557954781712340620170655683791793931007133064255451357391979626697304635614992632248742388035569221861493574894675016412037120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) = N3.frac (8288806566015829800687246628733894880156044034139042320634319753107872907258399750462719630171795953112115675394912031502595833197181734830271447) (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131412506160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8288806566015829800687246628733894880156044034139042320634319753107872907258399750462719630171795953112115675394912031502595833197181734830271447 : Int) * 1131412506160 + (1 : Int) * 289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240) * (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) = (8288806566271979347153942509644805703379792717041916914091843544818856027038333007939363705784859226821646608306155823793627680176580343095421911 : Int) * 289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 * 1131412506160 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogUp - q11EdgeS003G024082F00LogDown) / q11EdgeS003G024082F00LogDown)) = N3.frac (8288806566271979347153942509644805703379792717041916914091843544818856027038333007939363705784859226821646608306155823793627680176580343095421911) (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G024082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8288806566271979347153942509644805703379792717041916914091843544818856027038333007939363705784859226821646608306155823793627680176580343095421911 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240) * (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 : Int) = (58263151548232472660756614294159596203720004767593343603070039694528230389658982981700110530276559179364192843891082079122574338544790491491427272568981477842471 : Int) * 289810800319631759595962518191850227753140487651968132687549245947669754519182431255692456942354432683153163878738830083335005266889976263726858240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogUp - q11EdgeS003G024082F00LogDown) / q11EdgeS003G024082F00LogDown)) + ((q11EdgeS003G024082F00LogK : Rat) * L2.hi)) = N3.frac (58263151548232472660756614294159596203720004767593343603070039694528230389658982981700110530276559179364192843891082079122574338544790491491427272568981477842471) (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2317817012754 : Int) * 27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 ≤ (58263151548208044336311143485905006412611900921802248900181896650624658194179315172300304128872626530319507061141703368440212135136248876159735041791177109938649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26013345314448826422862604127737141284766614076114545742166780851794233290690249626851019036569835935261416300213076584924451321212941952588530823755269484314624 rfl
  have hInt114 : (58263151548208044336311143485905006412611900921802248900181896650624658194179315172300304128872626530319507061141703368440212135136248876159735041791177109938649 : Int) * 1099511627776 < ((2317817012754 : Int)+1) * 27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625166373748477310578035195673868289469348567696502068154001423183427319430755551189719731278601629889146356069236769885787065598312192435469176244730515685375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogK : Rat) * L2.lo))) = N3.frac (2317817012754) 1099511627776 := root129_rdn_cert (2317817012754 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2317817012756 : Int)-1) * 27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 < (58263151548232472660756614294159596203720004767593343603070039694528230389658982981700110530276559179364192843891082079122574338544790491491427272568981477842471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25234060401131383624116363448749201981142874649816744584194096409800194905498494435713118907715594723324940478974989192657819949987050630720857948969365716074495 rfl
  have hInt118 : (58263151548232472660756614294159596203720004767593343603070039694528230389658982981700110530276559179364192843891082079122574338544790491491427272568981477842471 : Int) * 1099511627776 ≤ (2317817012756 : Int) * 27638511688197303733440639323411009574235962643811047810320782274977660610121005178040738767848437565150562656282313354810238386811254145024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2404451287065920109324275874661807593093087993994303226126685865177465704622510742327619860132842841825622177307324162152418436824203514303142051030634283925504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogUp - q11EdgeS003G024082F00LogDown) / q11EdgeS003G024082F00LogDown)) + ((q11EdgeS003G024082F00LogK : Rat) * L2.hi))) = N3.frac (2317817012756) 1099511627776 := root129_rup_cert (2317817012756 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G024082F00LogPositive.lo = N3.frac (1158908506377) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G024082F00LogPositive.hi = N3.frac (579454253189) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2317817012754 : Int) * 549755813888 = (1158908506377 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogK : Rat) * L2.lo))) = q11EdgeS003G024082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2317817012756 : Int) * 274877906944 = (579454253189 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F00LogY * q11EdgeS003G024082F00LogP6) / ((1 : Rat) - (q11EdgeS003G024082F00LogY ^ 2))))) + ((q11EdgeS003G024082F00LogUp - q11EdgeS003G024082F00LogDown) / q11EdgeS003G024082F00LogDown)) + ((q11EdgeS003G024082F00LogK : Rat) * L2.hi))) = q11EdgeS003G024082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G024082F00LogValue : QI := ⟨((1158908506377 : Rat) / 549755813888), ((579454253189 : Rat) / 274877906944)⟩
theorem q11EdgeS003G024082F00LogValue_exact : logI q11EdgeS003G024082F00LogArgument = q11EdgeS003G024082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082F00LogArgument q11EdgeS003G024082F00LogK q11EdgeS003G024082F00LogPositive q11EdgeS003G024082F00LogValue q11EdgeS003G024082F00LogK_exact q11EdgeS003G024082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00LogArgument = N3.frac (215354967778657797889125832795120134799182601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (215354967778657797889125832795120134799182601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215354967778657797889125832795120134799182600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F00LogPositive.lo = N3.frac (1158908506377) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G024082F00LogPositive.hi = N3.frac (579454253189) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G024082F00LogValue.lo = N3.frac (1158908506377) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G024082F00LogValue.hi = N3.frac (579454253189) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1158908506377 : Int) * 549755813888 = (1158908506377 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G024082F00LogPositive.lo = q11EdgeS003G024082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (579454253189 : Int) * 274877906944 = (579454253189 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G024082F00LogPositive.hi = q11EdgeS003G024082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082F00AtanMagnitude : Rat := ((14572129121261817746301 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082F00AtanReduced : Rat := ((1734364624850000000000 : Rat) / 14572129121261817746301)
def q11EdgeS003G024082F00AtanRatio : Rat := ((1734364624850000000000 : Rat) / 14572129121261817746301)
def q11EdgeS003G024082F00AtanDown : Rat := ((130863105587 : Rat) / 1099511627776)
def q11EdgeS003G024082F00AtanUp : Rat := ((32715776397 : Rat) / 274877906944)
def q11EdgeS003G024082F00AtanIndex : Nat := 0
theorem q11EdgeS003G024082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082F00AtanArgument = q11EdgeS003G024082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082F00AtanArgument = N3.frac (14572129121261817746301) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (14572129121261817746301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14572129121261817746301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082F00AtanMagnitude = N3.frac (14572129121261817746301) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14572129121261817746301 : Int) * 1734364624850000000000 = (14572129121261817746301 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082F00AtanArgument = q11EdgeS003G024082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082F00AtanMagnitude = q11EdgeS003G024082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G024082F00AtanMagnitude = N3.frac (14572129121261817746301) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (14572129121261817746301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12837764496411817746300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (14572129121261817746301 : Int) = (1734364624850000000000 : Int) * 1 * (14572129121261817746301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082F00AtanMagnitude) = N3.frac (1734364624850000000000) (14572129121261817746301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082F00AtanReduced = N3.frac (1734364624850000000000) (14572129121261817746301) := rfl
  have hInt14 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 14572129121261817746301 = (1734364624850000000000 : Int) * 14572129121261817746301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082F00AtanMagnitude) = q11EdgeS003G024082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082F00AtanIndex_exact : atIdx q11EdgeS003G024082F00AtanReduced = q11EdgeS003G024082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G024082F00AtanReduced = N3.frac (1734364624850000000000) (14572129121261817746301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14572129121261817746301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14572129121261817746300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1734364624850000000000 : Int) * 8 < (1 : Int) * 14572129121261817746301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697212122461817746300 rfl
  have hBridge13 : q11EdgeS003G024082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G024082F00AtanIndex]
theorem q11EdgeS003G024082F00AtanRatio_exact : (q11EdgeS003G024082F00AtanReduced - (q11EdgeS003G024082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082F00AtanReduced * ((q11EdgeS003G024082F00AtanIndex : Rat) / 4)) = q11EdgeS003G024082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G024082F00AtanReduced = N3.frac (1734364624850000000000) (14572129121261817746301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G024082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G024082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G024082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 1 - (0 : Int) * 14572129121261817746301) * (14572129121261817746301 : Int) = (1734364624850000000000 : Int) * 14572129121261817746301 * 1 := rfl
  have hBridge16 : (q11EdgeS003G024082F00AtanReduced - ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1734364624850000000000) (14572129121261817746301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14572129121261817746301 * 1 := rfl
  have hBridge22 : (q11EdgeS003G024082F00AtanReduced * ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082F00AtanReduced * ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1734364624850000000000 : Int) * 1 * (14572129121261817746301 : Int) = (1734364624850000000000 : Int) * 14572129121261817746301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F00AtanReduced - ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F00AtanReduced * ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1734364624850000000000) (14572129121261817746301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082F00AtanRatio = N3.frac (1734364624850000000000) (14572129121261817746301) := rfl
  have hInt35 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14572129121261817746301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1734364624850000000000 : Int) * 14572129121261817746301 = (1734364624850000000000 : Int) * 14572129121261817746301 := rfl
  have hBridge38 : ((q11EdgeS003G024082F00AtanReduced - ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F00AtanReduced * ((q11EdgeS003G024082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082F00AtanDown_exact : rdn q11EdgeS003G024082F00AtanRatio = q11EdgeS003G024082F00AtanDown := by
  have hBridge1 : q11EdgeS003G024082F00AtanRatio = N3.frac (1734364624850000000000) (14572129121261817746301) := rfl
  have hInt2 : 0 < (14572129121261817746301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130863105587 : Int) * 14572129121261817746301 ≤ (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2852297427861858316313 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 < ((130863105587 : Int)+1) * 14572129121261817746301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11719831693399959429987 rfl
  have hBridge5 : (rdn q11EdgeS003G024082F00AtanRatio) = N3.frac (130863105587) 1099511627776 := root129_rdn_cert (130863105587 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130863105587 : Int) * 1099511627776 = (130863105587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082F00AtanRatio) = q11EdgeS003G024082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082F00AtanUp_exact : rup q11EdgeS003G024082F00AtanRatio = q11EdgeS003G024082F00AtanUp := by
  have hBridge1 : q11EdgeS003G024082F00AtanRatio = N3.frac (1734364624850000000000) (14572129121261817746301) := rfl
  have hInt2 : 0 < (14572129121261817746301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130863105588 : Int)-1) * 14572129121261817746301 < (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2852297427861858316312 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 ≤ (130863105588 : Int) * 14572129121261817746301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11719831693399959429988 rfl
  have hBridge5 : (rup q11EdgeS003G024082F00AtanRatio) = N3.frac (130863105588) 1099511627776 := root129_rup_cert (130863105588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F00AtanUp = N3.frac (32715776397) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130863105588 : Int) * 274877906944 = (32715776397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082F00AtanRatio) = q11EdgeS003G024082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082F00AtanH0 : Rat := ((8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G024082F00AtanH1 : Rat := ((2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G024082F00AtanH2 : Rat := ((1212170855855062054244519523802768036926301164984206126730540367469059362013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G024082F00AtanH3 : Rat := ((143113004163232614515515741400210046958694139650479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G024082F00AtanH4 : Rat := ((13144057644126052126236815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F00AtanP1 : Rat := ((17125152403874310614569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082F00AtanP2 : Rat := ((293270844855922079453873853369362022475055761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082F00AtanP3 : Rat := ((5022307913770644000341415833233692582392808274273758475872453982009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082F00AtanP4 : Rat := ((86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082F00AtanP5 : Rat := ((1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082F00AtanP6 : Rat := ((25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082F00AtanH6_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 6 0 = q11EdgeS003G024082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082F00AtanH5_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 5 1 = q11EdgeS003G024082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17125152403874310614569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH6)) = q11EdgeS003G024082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F00AtanDown ^ 2) 5 0 q11EdgeS003G024082F00AtanH6 q11EdgeS003G024082F00AtanH5 q11EdgeS003G024082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a078b97e9ddf2f84 : q11EdgeS003G024082F00AtanH4 = N3.frac (13144057644126052126236815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanH4_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 4 2 = q11EdgeS003G024082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH4 = N3.frac (13144057644126052126236815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a078b97e9ddf2f84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17125152403874310614569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17125152403874310614569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH5) = N3.frac (-17125152403874310614569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17125152403874310614569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13144057644126052126236815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH5)) = N3.frac (13144057644126052126236815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13144057644126052126236815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13144057644126052126236815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH5)) = q11EdgeS003G024082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F00AtanDown ^ 2) 4 1 q11EdgeS003G024082F00AtanH5 q11EdgeS003G024082F00AtanH4 q11EdgeS003G024082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f94a079e22be69a2 : q11EdgeS003G024082F00AtanH3 = N3.frac (143113004163232614515515741400210046958694139650479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanH3_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 3 3 = q11EdgeS003G024082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH3 = N3.frac (143113004163232614515515741400210046958694139650479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f94a079e22be69a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F00AtanH4 = N3.frac (13144057644126052126236815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a078b97e9ddf2f84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17125152403874310614569 : Int) * (13144057644126052126236815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-225093990360967769521293862671710283891883157735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH4) = N3.frac (-225093990360967769521293862671710283891883157735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-225093990360967769521293862671710283891883157735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143113004163232614515515741400210046958694139650479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH4)) = N3.frac (143113004163232614515515741400210046958694139650479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143113004163232614515515741400210046958694139650479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143113004163232614515515741400210046958694139650479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH4)) = q11EdgeS003G024082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F00AtanDown ^ 2) 3 2 q11EdgeS003G024082F00AtanH4 q11EdgeS003G024082F00AtanH3 q11EdgeS003G024082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_100ac921b9534fd7 : q11EdgeS003G024082F00AtanH2 = N3.frac (1212170855855062054244519523802768036926301164984206126730540367469059362013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanH2_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 2 4 = q11EdgeS003G024082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH2 = N3.frac (1212170855855062054244519523802768036926301164984206126730540367469059362013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_100ac921b9534fd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F00AtanH3 = N3.frac (143113004163232614515515741400210046958694139650479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f94a079e22be69a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17125152403874310614569 : Int) * (143113004163232614515515741400210046958694139650479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2450832007271657231341128842414898908429035110119562249546546005345228551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH3) = N3.frac (-2450832007271657231341128842414898908429035110119562249546546005345228551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2450832007271657231341128842414898908429035110119562249546546005345228551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212170855855062054244519523802768036926301164984206126730540367469059362013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH3)) = N3.frac (1212170855855062054244519523802768036926301164984206126730540367469059362013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212170855855062054244519523802768036926301164984206126730540367469059362013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212170855855062054244519523802768036926301164984206126730540367469059362013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH3)) = q11EdgeS003G024082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F00AtanDown ^ 2) 2 3 q11EdgeS003G024082F00AtanH3 q11EdgeS003G024082F00AtanH2 q11EdgeS003G024082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca3a571bfba17af4 : q11EdgeS003G024082F00AtanH1 = N3.frac (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanH1_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 1 5 = q11EdgeS003G024082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH1 = N3.frac (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca3a571bfba17af4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F00AtanH2 = N3.frac (1212170855855062054244519523802768036926301164984206126730540367469059362013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_100ac921b9534fd7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17125152403874310614569 : Int) * (1212170855855062054244519523802768036926301164984206126730540367469059362013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20758610646052696403904919889267546225476156475739361065544157829291618808869910253132929082967397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH2) = N3.frac (-20758610646052696403904919889267546225476156475739361065544157829291618808869910253132929082967397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20758610646052696403904919889267546225476156475739361065544157829291618808869910253132929082967397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH2)) = N3.frac (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH2)) = q11EdgeS003G024082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F00AtanDown ^ 2) 1 4 q11EdgeS003G024082F00AtanH2 q11EdgeS003G024082F00AtanH1 q11EdgeS003G024082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23bed24774bc58ac : q11EdgeS003G024082F00AtanH0 = N3.frac (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanH0_exact : hsum (-q11EdgeS003G024082F00AtanDown ^ 2) 0 6 = q11EdgeS003G024082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge8 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (-17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F00AtanH0 = N3.frac (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23bed24774bc58ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F00AtanH1 = N3.frac (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca3a571bfba17af4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17125152403874310614569 : Int) * (2446306415842598448762345150736565146140647566846194588223288899205372164467769925023388281328777883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-41893370197880023760445977361758977878562740071294547256598582292318569520107225780427589325139654256057979307831424777427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH1) = N3.frac (-41893370197880023760445977361758977878562740071294547256598582292318569520107225780427589325139654256057979307831424777427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-41893370197880023760445977361758977878562740071294547256598582292318569520107225780427589325139654256057979307831424777427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH1)) = N3.frac (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F00AtanDown ^ 2)) * q11EdgeS003G024082F00AtanH1)) = q11EdgeS003G024082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F00AtanDown ^ 2) 0 5 q11EdgeS003G024082F00AtanH1 q11EdgeS003G024082F00AtanH0 q11EdgeS003G024082F00AtanH1_exact hBridge33
theorem q11EdgeS003G024082F00AtanP0_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c617250b07f58b02 : q11EdgeS003G024082F00AtanP1 = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanP1_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP1 = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c617250b07f58b02
  have hBridge2 : q11EdgeS003G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge10 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17125152403874310614569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00AtanP0 * (q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17125152403874310614569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17125152403874310614569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F00AtanP0 * (q11EdgeS003G024082F00AtanDown ^ 2)) = q11EdgeS003G024082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00AtanDown ^ 2) 0 q11EdgeS003G024082F00AtanP0 q11EdgeS003G024082F00AtanP1 q11EdgeS003G024082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6744ac114a23829f : q11EdgeS003G024082F00AtanP2 = N3.frac (293270844855922079453873853369362022475055761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanP2_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP2 = N3.frac (293270844855922079453873853369362022475055761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6744ac114a23829f
  have hBridge2 : q11EdgeS003G024082F00AtanP1 = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c617250b07f58b02
  have hBridge3 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge10 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17125152403874310614569 : Int) * (17125152403874310614569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (293270844855922079453873853369362022475055761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00AtanP1 * (q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (293270844855922079453873853369362022475055761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293270844855922079453873853369362022475055761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (293270844855922079453873853369362022475055761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F00AtanP1 * (q11EdgeS003G024082F00AtanDown ^ 2)) = q11EdgeS003G024082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00AtanDown ^ 2) 1 q11EdgeS003G024082F00AtanP1 q11EdgeS003G024082F00AtanP2 q11EdgeS003G024082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_55e3bab75073e8e5 : q11EdgeS003G024082F00AtanP3 = N3.frac (5022307913770644000341415833233692582392808274273758475872453982009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanP3_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP3 = N3.frac (5022307913770644000341415833233692582392808274273758475872453982009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55e3bab75073e8e5
  have hBridge2 : q11EdgeS003G024082F00AtanP2 = N3.frac (293270844855922079453873853369362022475055761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6744ac114a23829f
  have hBridge3 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge10 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293270844855922079453873853369362022475055761 : Int) * (17125152403874310614569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5022307913770644000341415833233692582392808274273758475872453982009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00AtanP2 * (q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (5022307913770644000341415833233692582392808274273758475872453982009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5022307913770644000341415833233692582392808274273758475872453982009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5022307913770644000341415833233692582392808274273758475872453982009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F00AtanP2 * (q11EdgeS003G024082F00AtanDown ^ 2)) = q11EdgeS003G024082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00AtanDown ^ 2) 2 q11EdgeS003G024082F00AtanP2 q11EdgeS003G024082F00AtanP3 q11EdgeS003G024082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_030873d419b5d8b6 : q11EdgeS003G024082F00AtanP4 = N3.frac (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanP4_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP4 = N3.frac (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_030873d419b5d8b6
  have hBridge2 : q11EdgeS003G024082F00AtanP3 = N3.frac (5022307913770644000341415833233692582392808274273758475872453982009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55e3bab75073e8e5
  have hBridge3 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge10 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5022307913770644000341415833233692582392808274273758475872453982009 : Int) * (17125152403874310614569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00AtanP3 * (q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F00AtanP3 * (q11EdgeS003G024082F00AtanDown ^ 2)) = q11EdgeS003G024082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00AtanDown ^ 2) 3 q11EdgeS003G024082F00AtanP3 q11EdgeS003G024082F00AtanP4 q11EdgeS003G024082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94ed2766ecebf6e6 : q11EdgeS003G024082F00AtanP5 = N3.frac (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanP5_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP5 = N3.frac (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94ed2766ecebf6e6
  have hBridge2 : q11EdgeS003G024082F00AtanP4 = N3.frac (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_030873d419b5d8b6
  have hBridge3 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge10 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86007788442506318011947894190973633710905613084406610913774850916697863117095460059289121 : Int) * (17125152403874310614569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00AtanP4 * (q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F00AtanP4 * (q11EdgeS003G024082F00AtanDown ^ 2)) = q11EdgeS003G024082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00AtanDown ^ 2) 4 q11EdgeS003G024082F00AtanP4 q11EdgeS003G024082F00AtanP5 q11EdgeS003G024082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5007a29fc511df7f : q11EdgeS003G024082F00AtanP6 = N3.frac (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanP6_exact : (q11EdgeS003G024082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G024082F00AtanP6 = N3.frac (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5007a29fc511df7f
  have hBridge2 : q11EdgeS003G024082F00AtanP5 = N3.frac (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94ed2766ecebf6e6
  have hBridge3 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130863105587 : Int) * (130863105587 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17125152403874310614569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F00AtanDown ^ 2) = (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanDown) := pow_two q11EdgeS003G024082F00AtanDown
  have hBridge10 : (q11EdgeS003G024082F00AtanDown ^ 2) = N3.frac (17125152403874310614569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1472896484998100221615879897139033381908872609960871097372496685635764115957366849940722382659584627558765803849 : Int) * (17125152403874310614569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F00AtanP5 * (q11EdgeS003G024082F00AtanDown ^ 2)) = N3.frac (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F00AtanP5 * (q11EdgeS003G024082F00AtanDown ^ 2)) = q11EdgeS003G024082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F00AtanDown ^ 2) 5 q11EdgeS003G024082F00AtanP5 q11EdgeS003G024082F00AtanP6 q11EdgeS003G024082F00AtanP5_exact hBridge19
def q11EdgeS003G024082F00AtanSeries : QI := ⟨((18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Rat) / (45045 * 2 ^ 520)), ((18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G024082F00AtanShifted : QI := ⟨((18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Rat) / (45045 * 2 ^ 520)), ((18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G024082F00AtanPositive : QI := ⟨((4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G024082F00AtanValue : QI := ⟨((399214609781 : Rat) / 274877906944), ((1596858439127 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2b171a118c235ffb : q11EdgeS003G024082F00AtanSeries.lo = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c1d0c378c8680f8 : q11EdgeS003G024082F00AtanSeries.hi = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanSeries_exact : atser q11EdgeS003G024082F00AtanRatio = q11EdgeS003G024082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082F00AtanRatio q11EdgeS003G024082F00AtanDown q11EdgeS003G024082F00AtanUp q11EdgeS003G024082F00AtanH0 q11EdgeS003G024082F00AtanP6 q11EdgeS003G024082F00AtanSeries
    q11EdgeS003G024082F00AtanDown_exact q11EdgeS003G024082F00AtanUp_exact q11EdgeS003G024082F00AtanH0_exact q11EdgeS003G024082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00AtanDown = N3.frac (130863105587) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082F00AtanUp = N3.frac (32715776397) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G024082F00AtanH0 = N3.frac (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23bed24774bc58ac
  have hBridge7 : q11EdgeS003G024082F00AtanP6 = N3.frac (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5007a29fc511df7f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130863105587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130863105587 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (130863105587 : Int) * (8905602457373258239397313953628677166673867832081964924701636088121025440768247513611293559790537931669346511577738639770413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1165414794695083359652468419157898001853578363703424961979660707871431388689968388770664928790522262955574283715887729574965313857597431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanH0) = N3.frac (1165414794695083359652468419157898001853578363703424961979660707871431388689968388770664928790522262955574283715887729574965313857597431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130863105587 : Int) * (25223576780723238491635227057008345396411267284467646307110678842311178451464592074523504709333331803222773653938098503273360495676081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) = N3.frac (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) / (13 : Rat)) = N3.frac (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1165414794695083359652468419157898001853578363703424961979660707871431388689968388770664928790522262955574283715887729574965313857597431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanH0) - ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) / (13 : Rat))) = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1165414794695083359652468419157898001853578363703424961979660707871431388689968388770664928790522262955574283715887729574965313857597431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3300835591537586704955443334650002371950733041523768363772795394236614668804410067440252769490779544143646935558303182795868439669973644853364547 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18315700466292427106158879073378111445358072013385687462246230090202353124800172383760385697453018063986606296769267428272854118578643449833674701223228234795483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanH0) + ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) / (13 : Rat))) = N3.frac (18315700466292427106158879073378111445358072013385687462246230090202353124800172383760385697453018063986606296769267428272854118578643449833674701223228234795483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32715776397 : Int) * 1099511627776 - (130863105587 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G024082F00AtanUp - q11EdgeS003G024082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18315700466292427106158879073378111445358072013385687462246230090202353124800172383760385697453018063986606296769267428272854118578643449833674701223228234795483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanH0) + ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F00AtanUp - q11EdgeS003G024082F00AtanDown)) = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082F00AtanSeries.lo = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b171a118c235ffb
  have hBridge52 : q11EdgeS003G024082F00AtanSeries.hi = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c1d0c378c8680f8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanH0) - ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) / (13 : Rat))) = q11EdgeS003G024082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanH0) + ((q11EdgeS003G024082F00AtanDown * q11EdgeS003G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F00AtanUp - q11EdgeS003G024082F00AtanDown)) = q11EdgeS003G024082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bcb3b23bd50157fd : q11EdgeS003G024082F00AtanShifted.lo = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f22ef0f7bc5281d5 : q11EdgeS003G024082F00AtanShifted.hi = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanShifted_exact : atanS q11EdgeS003G024082F00AtanReduced = q11EdgeS003G024082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082F00AtanReduced q11EdgeS003G024082F00AtanRatio q11EdgeS003G024082F00AtanIndex q11EdgeS003G024082F00AtanSeries q11EdgeS003G024082F00AtanShifted
    q11EdgeS003G024082F00AtanIndex_exact q11EdgeS003G024082F00AtanRatio_exact q11EdgeS003G024082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00AtanSeries.lo = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b171a118c235ffb
  have hBridge5 : q11EdgeS003G024082F00AtanSeries.hi = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c1d0c378c8680f8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G024082F00AtanSeries.lo) = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G024082F00AtanSeries.hi) = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G024082F00AtanShifted.lo = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcb3b23bd50157fd
  have hBridge17 : q11EdgeS003G024082F00AtanShifted.hi = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f22ef0f7bc5281d5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G024082F00AtanSeries.lo) = q11EdgeS003G024082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G024082F00AtanSeries.hi) = q11EdgeS003G024082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G024082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67c0ff8171e9e25b : q11EdgeS003G024082F00AtanPositive.lo = N3.frac (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8089363a413406c5 : q11EdgeS003G024082F00AtanPositive.hi = N3.frac (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F00AtanPositive_exact : atanP q11EdgeS003G024082F00AtanMagnitude = q11EdgeS003G024082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082F00AtanMagnitude q11EdgeS003G024082F00AtanReduced q11EdgeS003G024082F00AtanShifted q11EdgeS003G024082F00AtanPositive
    q11EdgeS003G024082F00AtanReduced_exact q11EdgeS003G024082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00AtanMagnitude = N3.frac (14572129121261817746301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (14572129121261817746301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12837764496411817746300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082F00AtanShifted.lo = N3.frac (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcb3b23bd50157fd
  have hBridge24 : q11EdgeS003G024082F00AtanShifted.hi = N3.frac (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f22ef0f7bc5281d5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18315700466433046269607862943440695492574105189628133065582573715692803850046497253735522039811337252399101292610161832385217879906968903898148242034850075773403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F00AtanShifted.hi) = N3.frac (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18315700466269552315509523597512770223048947496948068882268470375441407652718112644105571135685657112294035194528351955009435077521868081546761783864394418484773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F00AtanShifted.lo) = N3.frac (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082F00AtanPositive.lo = N3.frac (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67c0ff8171e9e25b
  have hBridge46 : q11EdgeS003G024082F00AtanPositive.hi = N3.frac (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8089363a413406c5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F00AtanShifted.hi) = q11EdgeS003G024082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F00AtanShifted.lo) = q11EdgeS003G024082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082F00AtanValue_exact : atanI q11EdgeS003G024082F00AtanArgument = q11EdgeS003G024082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082F00AtanArgument q11EdgeS003G024082F00AtanMagnitude q11EdgeS003G024082F00AtanPositive q11EdgeS003G024082F00AtanValue
    q11EdgeS003G024082F00AtanMagnitude_exact q11EdgeS003G024082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00AtanArgument = N3.frac (14572129121261817746301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (14572129121261817746301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14572129121261817746301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F00AtanPositive.lo = N3.frac (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67c0ff8171e9e25b
  have hBridge10 : q11EdgeS003G024082F00AtanPositive.hi = N3.frac (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8089363a413406c5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596858439124 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2555985093401221412741019643865017996784730396509174181821067605024337553881920444290973572778166392241334119433864527338095962360467487802437932920454395840112748749737951232 rfl
  have hInt13 : (4282930333255555992485532619016364765761533054988607504998299001580006755840631102507051350828976317259327604338933682076602692001191549546009906883766772478648861540423343057 : Int) * 1099511627776 < ((1596858439124 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 393012505252412797953862954006966079447242422771022887024429588493469383299050862203364453398240662935899694296654340634107864061720662799305737584814442559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G024082F00AtanPositive.lo) = N3.frac (1596858439124) 1099511627776 := root129_rdn_cert (1596858439124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596858439127 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86706640558644301281520281569341465811808606227005061791820377226770869530703721899854781723243075575485064382058340827833805140632629407404076210877621945878453218101428223 rfl
  have hInt17 : (4282930333258674392198503378835955974334942268940035299969647909489186141555044146977408919300237316600810107192628558336371437104105863062189790040430166411753824704961405999 : Int) * 1099511627776 ≤ (1596858439127 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2862290958094989909413362316302642610420164213053192007053676816291036067650267584594483244453163979601748749348460527144370021281555521194339594294391216454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G024082F00AtanPositive.hi) = N3.frac (1596858439127) 1099511627776 := root129_rup_cert (1596858439127 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082F00AtanValue.lo = N3.frac (399214609781) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G024082F00AtanValue.hi = N3.frac (1596858439127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596858439124 : Int) * 274877906944 = (399214609781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082F00AtanPositive.lo) = q11EdgeS003G024082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596858439127 : Int) * 1099511627776 = (1596858439127 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082F00AtanPositive.hi) = q11EdgeS003G024082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082F00 : EV := ⟨⟨((355354119041 : Rat) / 549755813888), ((710708238087 : Rat) / 1099511627776)⟩, ⟨((1158908506377 : Rat) / 1099511627776), ((579454253189 : Rat) / 549755813888)⟩, ⟨((399214609781 : Rat) / 274877906944), ((1596858439127 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082F00AtU_exact : edge q11EdgeS003G024082F00U q11EdgeS003G024082Y = q11EdgeS003G024082F00 := by
  refine q11Edge082_exact q11EdgeS003G024082F00U q11EdgeS003G024082Y q11EdgeS003G024082F00LogArgument q11EdgeS003G024082F00AtanArgument q11EdgeS003G024082F00LogValue q11EdgeS003G024082F00AtanValue q11EdgeS003G024082F00
    q11EdgeS003G024082F00LogArgument_exact q11EdgeS003G024082F00AtanArgument_exact q11EdgeS003G024082F00LogValue_exact q11EdgeS003G024082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F00U = N3.frac (14572129121261817746301) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (14572129121261817746301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14572129121261817746301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082F00LogValue.lo = N3.frac (1158908506377) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G024082F00LogValue.hi = N3.frac (579454253189) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1158908506377 : Int) * (1099511627776 : Int) = (1158908506377 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) = N3.frac (1158908506377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (579454253189 : Int) * (549755813888 : Int) = (579454253189 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) = N3.frac (579454253189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082F00AtanValue.lo = N3.frac (399214609781) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G024082F00AtanValue.hi = N3.frac (1596858439127) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1158908506377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59396878601 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) - (1 : Rat)) = N3.frac (59396878601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14572129121261817746301 : Int) * (59396878601 : Int) * (5623694317953189597804620677120000 : Int) = (865538984373684996613627913804901 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) - (1 : Rat))) = N3.frac (865538984373684996613627913804901) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (399214609781 : Int) * (2196755592950464686642429952 : Int) = (1081849526449161258840390625 : Int) * 1022944037313789449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.lo) = N3.frac (1081849526449161258840390625) (2196755592950464686642429952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((865538984373684996613627913804901 : Int) * 2196755592950464686642429952 + (1081849526449161258840390625 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (3635073772083537819245027913804901 : Int) * 5623694317953189597804620677120000 * 2196755592950464686642429952 := rfl
  have hBridge57 : ((q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.lo)) = N3.frac (3635073772083537819245027913804901) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((579454253189 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29698439301 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) - (1 : Rat)) = N3.frac (29698439301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14572129121261817746301 : Int) * (29698439301 : Int) * (2811847158976594798902310338560000 : Int) = (432769492194128562867444865775601 : Int) * 5114720186568947245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) - (1 : Rat))) = N3.frac (432769492194128562867444865775601) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1596858439127 : Int) * (8787022371801858746569719808 : Int) = (4327398105804774869540546875 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.hi) = N3.frac (4327398105804774869540546875) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((432769492194128562867444865775601 : Int) * 8787022371801858746569719808 + (4327398105804774869540546875 : Int) * 2811847158976594798902310338560000) * (2811847158976594798902310338560000 : Int) = (1817536886051656521120419865775601 : Int) * 2811847158976594798902310338560000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.hi)) = N3.frac (1817536886051656521120419865775601) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (710708238082 : Int) * 5623694317953189597804620677120000 ≤ (3635073772083537819245027913804901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5149015083145724187883110112690176 rfl
  have hInt80 : (3635073772083537819245027913804901 : Int) * 1099511627776 < ((710708238082 : Int)+1) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474679234807465409921510564429823 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.lo))) = N3.frac (710708238082) 1099511627776 := root129_rdn_cert (710708238082 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2811847158976594798902310338560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((710708238087 : Int)-1) * 2811847158976594798902310338560000 < (1817536886051656521120419865775601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2198662718545702378738741858533375 rfl
  have hInt84 : (1817536886051656521120419865775601 : Int) * 1099511627776 ≤ (710708238087 : Int) * 2811847158976594798902310338560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613184440430892420163568480026624 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.hi))) = N3.frac (710708238087) 1099511627776 := root129_rup_cert (710708238087 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082F00.g.lo = N3.frac (355354119041) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (710708238082 : Int) * 549755813888 = (355354119041 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.lo))) = q11EdgeS003G024082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082F00.g.hi = N3.frac (710708238087) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (710708238087 : Int) * 1099511627776 = (710708238087 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F00AtanValue.hi))) = q11EdgeS003G024082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082F00.l.lo = N3.frac (1158908506377) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1158908506377 : Int) * 1099511627776 = (1158908506377 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.lo) = q11EdgeS003G024082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082F00.l.hi = N3.frac (579454253189) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (579454253189 : Int) * 549755813888 = (579454253189 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F00LogValue.hi) = q11EdgeS003G024082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082F00.a.lo = N3.frac (399214609781) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (399214609781 : Int) * 274877906944 = (399214609781 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G024082F00AtanValue.lo = q11EdgeS003G024082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082F00.a.hi = N3.frac (1596858439127) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1596858439127 : Int) * 1099511627776 = (1596858439127 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082F00AtanValue.hi = q11EdgeS003G024082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082F00_exact : edge (q11EdgeS003G024082X + frequencyEdge 0) q11EdgeS003G024082Y = q11EdgeS003G024082F00 := by
  rw [q11EdgeS003G024082F00U_exact]
  exact q11EdgeS003G024082F00AtU_exact

end Li2Lean.P0.Q11Data
end
